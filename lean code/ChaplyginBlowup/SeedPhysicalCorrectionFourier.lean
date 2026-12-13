import ChaplyginBlowup.ConjugatingWeightReciprocalTrace
import ChaplyginBlowup.WeakFourierRealTrace
import ChaplyginBlowup.SeedCorrectedInitialSobolev

/-! Fourier control of the physical velocity difference represented by the
weighted correction jets, including the initial time of the exact seed. -/
noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped FourierTransform ENNReal

namespace ChaplyginBlowup.Sobolev

/-- Decrease the actual Fourier weight without increasing the bound or
changing the physical representative. -/
theorem HasNormAtMost.of_le_order {s m B : ℝ} {f : Space → ℝ}
    (h : HasNormAtMost m f B) (hs : s ≤ m) : HasNormAtMost s f B := by
  obtain ⟨U,G,u,g,bound⟩ := h
  let F (ξ : Space) := weight s ξ • (𝓕 U) ξ
  have pos (ξ : Space) : 0 < 1+‖(2*Real.pi) • ξ‖^2 := by positivity
  have weights (j : ℝ) (ξ : Space) : 0 < weight j ξ := Real.rpow_pos_of_pos (pos ξ) _
  have mono (ξ : Space) : weight s ξ ≤ weight m ξ :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
      (div_le_div_of_nonneg_right hs (by norm_num))
  have cont : Continuous (weight s) := by
    let L := (2*Real.pi) • ContinuousLinearMap.id ℝ Space
    have hc : Continuous (fun ξ : Space => 1+‖L ξ‖^2) := continuous_const.add (L.continuous.norm.pow 2)
    exact hc.rpow_const (fun ξ => Or.inl (pos ξ).ne')
  have measurable : AEStronglyMeasurable F volume := cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have dom : ∀ᵐ ξ ∂volume, ‖F ξ‖ ≤ ‖G ξ‖ := by
    filter_upwards [g] with ξ hξ
    change ‖weight s ξ • (𝓕 U) ξ‖ ≤ ‖G ξ‖
    rw [hξ,norm_smul,norm_smul,Real.norm_of_nonneg (weights s ξ).le,Real.norm_of_nonneg (weights m ξ).le]
    exact mul_le_mul_of_nonneg_right (mono ξ) (norm_nonneg _)
  have mem := (Lp.memLp G).of_le measurable dom
  refine ⟨U,mem.toLp F,u,mem.coeFn_toLp,le_trans (Lp.norm_le_norm_of_ae_le ?_) bound⟩
  filter_upwards [mem.coeFn_toLp,dom] with ξ hξ hj
  simpa only [hξ] using hj

end ChaplyginBlowup.Sobolev

namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev

/-- The Newton output supplies `U` and its zeroth representative with precisely
this weight. The constant precedes the time interval, weight, radius, and
physical correction, so any Mach bound on the actual weighted trace passes
to the unweighted physical velocity difference. -/
theorem correction_velocity_fourier_of_weighted_jets {s : ℝ} (q : ℕ) (hs : s ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R : ℝ}, 0 ≤ T → 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ (U : List Space → Trace T (HilbertSpatialL2 AcousticFibre))
        (ζ : Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • ζ t x) →
      ∀ (i : Fin 3) t, HasNormAtMost s (fun x => (ζ t x).snd i)
        (C*‖spatialSobolevTraceSize U q‖) := by
  let P (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)
  let L (i : Fin 3) := (Complex.ofRealCLM.comp (P i)).compLpL 2 (volume : Measure Space)
  let K := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
  let M := ∑ i : Fin 3, ‖L i‖
  let c := (2:ℝ)^q*M*K
  have hK : 0 < K := by dsimp only [K]; positivity
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by positivity) hM) hK.le
  refine ⟨c+1,by linarith,?_⟩
  intro T a R hT ha ha' hR U ζ weak rep i t
  obtain ⟨Y,hy,ybase,size⟩ := exists_conjugatingWeight_reciprocal_sobolevTrace hT ha ha' hR U weak
  have words (k : ℕ) (hk : k ≤ q) (l : Fin k → Fin 3) (t : Icc (0:ℝ) T) :
      ‖Y (List.ofFn (fun j => axis (l j))) t‖ ≤ K*‖spatialSobolevTraceSize U q‖ := by
    have traceBound := ((Y ((List.ofFn l).map axis)).norm_coe_le_norm t).trans
      ((norm_coordinate_traceWord_le_sobolevTraceSize Y hk l).trans (size q))
    simpa only [List.map_ofFn,Function.comp_def] using traceBound
  obtain ⟨G,cap,transform⟩ := exists_weightedTransform_trace_of_real_component
    (mul_nonneg hK.le (norm_nonneg _)) q (P i) Y (fun t => hy q t) words
  have hrep : (L i (Y [] t) : Space → ℂ) =ᵐ[volume] (fun x => ((ζ t x).snd i : ℂ)) := by
    filter_upwards [(Complex.ofRealCLM.comp (P i)).coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (Y [] t),
      ybase t, rep t] with x h₁ h₂ h₃
    change L i (Y [] t) x = _ at h₁ ⊢
    rw [h₁,h₂,h₃,inv_smul_smul₀ (conjugatingWeight_pos a R x).ne']
    rfl
  apply HasNormAtMost.of_le_order (m := (q:ℝ)) _ hs
  refine ⟨L i (Y [] t),G t,hrep,transform t,?_⟩
  have hi : ‖L i‖ ≤ M := Finset.single_le_sum (fun j _ => norm_nonneg (L j)) (Finset.mem_univ i)
  refine ((G.norm_coe_le_norm t).trans cap).trans ?_
  change (2:ℝ)^q*(‖L i‖*(K*‖spatialSobolevTraceSize U q‖)) ≤ _
  calc
    _ ≤ (2:ℝ)^q*(M*(K*‖spatialSobolevTraceSize U q‖)) := by gcongr
    _ = c*‖spatialSobolevTraceSize U q‖ := by dsimp only [c]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end ChaplyginBlowup.Seed
