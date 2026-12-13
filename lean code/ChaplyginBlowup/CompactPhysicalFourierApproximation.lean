import ChaplyginBlowup.CompactFourierApproximation

/-! Construct the original (possibly noncompact) reference Fourier data
before choosing the two compact cutoffs in Chapter 7. -/

noncomputable section
open Set Filter MeasureTheory FourierTransform Finset
open scoped ContDiff FourierTransform ENNReal
namespace ChaplyginBlowup.Gluing
open Sobolev

/-- Fouriers of a reference component are realized in the physical L² class
at every real order. No absolute integrability of the original field is needed. -/
theorem exists_weightedProjection_of_global_tensors {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : Space → E}
    (hf : ContDiff ℝ ∞ f) (h₂ : ∀ n, MemLp (iteratedFDeriv ℝ n f) 2 (volume : Measure Space))
    (P : E →L[ℝ] ℝ) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (s : ℝ) :
    ∃ u g : Sobolev.SpatialL2, (u : Space → ℂ) =ᵐ[volume] (fun x => (P (f x) : ℂ)) ∧
      IsWeightedTransform s u g := by
  obtain ⟨m,hm⟩ := exists_nat_ge s
  let a (j : ℕ) := (eLpNorm (iteratedFDeriv ℝ j f) 2 (volume : Measure Space)).toReal
  let B := ∑ j ∈ range (m+1), a j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hT (j : ℕ) (hj : j ≤ m) :
      eLpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ ENNReal.ofReal B := by
    have h : a j ≤ B := single_le_sum (fun i _ => (ENNReal.toReal_nonneg : 0 ≤ a i))
      (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (ENNReal.ofReal_toReal (h₂ j).2.ne).symm.le.trans (ENNReal.ofReal_le_ofReal h)
  obtain ⟨u,H,hu,hmU,_⟩ := exists_weightedProjection_of_tensor_bounds hf P hP m hB hT
  let F (ξ : Space) := weight s ξ • (𝓕 u) ξ
  have hc : Continuous (weight s) := by
    let D : Space →L[ℝ] Space := (2*Real.pi) • ContinuousLinearMap.id ℝ Space
    have hC : Continuous (fun ξ : Space => 1+‖D ξ‖^2) := continuous_const.add (D.continuous.norm.pow 2)
    exact hC.rpow_const (fun ξ => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖D ξ‖)).ne')
  have hSmall : ∀ᵐ ξ ∂volume, ‖F ξ‖ ≤ ‖H ξ‖ := by
    filter_upwards [hmU] with ξ h
    dsimp only [F]
    rw [h,norm_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ weight s ξ from Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (show 0 ≤ weight m ξ from Real.rpow_nonneg (by positivity) _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
      (div_le_div_of_nonneg_right hm (by norm_num))
  have hMem : MemLp F 2 (volume : Measure Space) := (Lp.memLp H).mono
    (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 u))) hSmall
  exact ⟨u,hMem.toLp F,hu,hMem.coeFn_toLp⟩

/-- The original Fourier representatives depend only on the reference data
and the fixed real order. Each tolerance then gives a single radius for
the interior approximation, the exterior H⁴ bound and the central cone. -/
theorem exists_fourier_approximation_of_physical_data (s : ℝ) (d : Data)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    (hv₂ : ∀ n, MemLp (iteratedFDeriv ℝ n d.v) 2 (volume : Measure Space))
    (hρ₂ : ∀ n, MemLp (iteratedFDeriv ℝ n (fun x => d.ρ x-1)) 2 (volume : Measure Space)) :
    ∃ (U G : Fin 3 → Sobolev.SpatialL2) (u g : Sobolev.SpatialL2),
      (∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((d.v x i : ℝ) : ℂ)) ∧
      (∀ i, IsWeightedTransform s (U i) (G i)) ∧
      ((u : Space → ℂ) =ᵐ[volume] fun x => ((d.ρ x-1 : ℝ) : ℂ)) ∧ IsWeightedTransform s u g ∧
      ∀ {speed T ζ : ℝ}, 0 ≤ speed → 0 ≤ T → 0 < ζ → ∃ R : ℝ, 8*(1+speed*T) < R ∧
      ∃ (V K : Fin 3 → Sobolev.SpatialL2) (v k : Sobolev.SpatialL2),
        (∀ i, (V i : Space → ℂ) =ᵐ[volume] fun x => (((compactReferenceData R d).v x i : ℝ) : ℂ)) ∧
        (∀ i, IsWeightedTransform s (V i) (K i)) ∧
        ((v : Space → ℂ) =ᵐ[volume] fun x => (((compactReferenceData R d).ρ x-1 : ℝ) : ℂ)) ∧ IsWeightedTransform s v k ∧
        Real.sqrt (∑ i, ‖K i-G i‖^2)+‖k-g‖ < ζ/2 ∧
        dataSize s (compactReferenceData R d) ≤ ENNReal.ofReal (Real.sqrt (∑ i, ‖G i‖^2)+‖g‖+ζ/2) ∧
        dataSize 4 (compactExteriorData R d) < ENNReal.ofReal (ζ/2) := by
  have hVel (i : Fin 3) := exists_weightedProjection_of_global_tensors hv hv₂ (EuclideanSpace.proj i)
    (fun x => PiLp.norm_apply_le x i) s
  choose U G hU hG using hVel
  obtain ⟨u,g,hu,hg⟩ := exists_weightedProjection_of_global_tensors hρ hρ₂ (ContinuousLinearMap.id ℝ ℝ) (fun _ => le_rfl) s
  refine ⟨U,G,u,g,hU,hG,hu,hg,?_⟩
  intro speed T ζ hSpeed hT hζ
  have hGeom : 0 ≤ speed*T/3 := by positivity
  obtain ⟨R,hR,hData⟩ := exists_compact_fourier_approximation hGeom hζ d hv hρ hv₂ hρ₂ U G u g hU hG hu hg
  refine ⟨R,?_,hData⟩
  linarith only [hR]

end ChaplyginBlowup.Gluing
