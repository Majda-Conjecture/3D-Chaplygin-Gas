import ChaplyginBlowup.ReferenceInitialFourierFromSeedTail
import ChaplyginBlowup.ReferenceDensityFourierAtRealOrder
import ChaplyginBlowup.OuterReferenceSoundLimit

/-! The reference velocity and density at time zero, at the real order
of the exact seed. The same reference sound speed enters the
reciprocal composition and the old-time comparison. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

private abbrev initialSoundPerturbation (v : Flow) (x : Space) : ℝ := (v.trace.ρ x)⁻¹-1

set_option maxHeartbeats 14000000 in
theorem exists_reference_initial_fourier_of_actual_stages {s : ℝ} (hs : 0 < s)
    (m : ℕ) (hsm : s ≤ (m:ℝ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {z Bv Bc : ℝ}, 2 ≤ z →
    ∀ (w : Flow) (u : ℕ → Flow) (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n)
      (q : ℕ → ℕ), Monotone q → Tendsto q atTop atTop → m ≤ q 0 →
    ∀ (V : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space))
      (C : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ)),
      (∀ n, HasSpatialWeakDerivativesTo (q n) (fun l => V n l (leftEndpoint (hτ n)))) →
      (∀ n, HasSpatialWeakDerivativesTo (q n) (fun l => C n l (leftEndpoint (hτ n)))) →
      (∀ n, (V n [] (leftEndpoint (hτ n)) : Space → Space) =ᵐ[volume] fun x =>
        (u (n+1)).trace.v x-(u n).trace.v x) →
      (∀ n, (C n [] (leftEndpoint (hτ n)) : Space → ℝ) =ᵐ[volume] fun x =>
        ((u (n+1)).trace.ρ x)⁻¹-((u n).trace.ρ x)⁻¹) →
      (∀ n, ‖spatialSobolevTraceSize (V n) (q n)+spatialSobolevTraceSize (C n) (q n)‖ ≤
        (outerLayerFrequency z n)⁻¹) →
      (∀ n, ContDiff ℝ ∞ (u n).trace.v ∧ ContDiff ℝ ∞ (initialSoundPerturbation (u n))) →
      ContDiff ℝ ∞ w.trace.v → ContDiff ℝ ∞ (initialSoundPerturbation w) →
      (∀ n (l : List (Fin 3)), MemLp (orderedDerivative (l.map axis) (initialSoundPerturbation (u n))) 2
        (volume : Measure Space)) →
      (∀ x, ‖initialSoundPerturbation w x‖ ≤ 1/2) →
      (∀ (l : List (Fin 3)) x,
        Tendsto (fun n => orderedDerivative (l.map axis) (u n).trace.v x) atTop
          (𝓝 (orderedDerivative (l.map axis) w.trace.v x)) ∧
        Tendsto (fun n => orderedDerivative (l.map axis) (initialSoundPerturbation (u n)) x) atTop
          (𝓝 (orderedDerivative (l.map axis) (initialSoundPerturbation w) x))) →
      (∀ i : Fin 3, HasNormAtMost s (fun x => (u 0).trace.v x i) Bv) →
      HasNormAtMost s (initialSoundPerturbation (u 0)) Bc →
      ∃ (U G : Fin 3 → Sobolev.SpatialL2) (p g : Sobolev.SpatialL2),
        (∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((w.trace.v x i : ℝ) : ℂ)) ∧
        (∀ i, IsWeightedTransform s (U i) (G i)) ∧
        ((p : Space → ℂ) =ᵐ[volume] fun x => ((w.trace.ρ x-1 : ℝ) : ℂ)) ∧
        IsWeightedTransform s p g ∧
        Real.sqrt (∑ i, ‖G i‖^2)+‖g‖ ≤ K*(3*Bv+Bc+4*((2:ℝ)^m*(2*(outerLayerFrequency z 0)⁻¹))) := by
  obtain ⟨K,hK,density⟩ := exists_reference_density_fourier_bound_of_sound hs
  refine ⟨K,hK,?_⟩
  intro z Bv Bc hz w u τ hτ q hq qTop hm V C hV hC repV repC hStep smooth hWv hWc stageC rangeWc limits seedV seedC
  let δ := (2:ℝ)^m*(2*(outerLayerFrequency z 0)⁻¹)
  have vStep (n : ℕ) : ‖spatialSobolevTraceSize (V n) (q n)‖ ≤ (outerLayerFrequency z n)⁻¹ :=
    (norm_le_norm_add_of_nonneg_traces (spatialSobolevTraceSize (V n) (q n))
      (spatialSobolevTraceSize (C n) (q n)) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)).trans (hStep n)
  have cStep (n : ℕ) : ‖spatialSobolevTraceSize (C n) (q n)‖ ≤ (outerLayerFrequency z n)⁻¹ := by
    have h := norm_le_norm_add_of_nonneg_traces (spatialSobolevTraceSize (C n) (q n))
      (spatialSobolevTraceSize (V n) (q n)) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    rw [add_comm] at h
    exact h.trans (hStep n)
  have cRep (n : ℕ) : (C n [] (leftEndpoint (hτ n)) : Space → ℝ) =ᵐ[volume] fun x =>
      initialSoundPerturbation (u (n+1)) x-initialSoundPerturbation (u n) x := by
    refine (repC n).trans (.of_forall fun x => ?_)
    dsimp only [initialSoundPerturbation]
    ring
  have vNorm (i : Fin 3) : HasNormAtMost s (fun x => w.trace.v x i) (Bv+δ) := by
    have proj : ‖(EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      change ‖x i‖ ≤ ‖x‖
      exact PiLp.norm_apply_le x i
    exact hasNormAtMost_reference_of_seed_and_old_windows hz m hsm τ hτ q hq hm
      (fun n => (u n).trace.v) (fun n => (smooth n).1) V hV repV vStep w.trace.v hWv
      (fun l x => (limits l x).1) (EuclideanSpace.proj i) proj (seedV i)
  have cNorm : HasNormAtMost s (initialSoundPerturbation w) (Bc+δ) :=
    hasNormAtMost_reference_of_seed_and_old_windows hz m hsm τ hτ q hq hm
      (fun n => initialSoundPerturbation (u n)) (fun n => (smooth n).2) C hC cRep cStep
      (initialSoundPerturbation w) hWc (fun l x => (limits l x).2)
      (ContinuousLinearMap.id ℝ ℝ) (by simp) seedC
  choose U G hU hG hGnorm using vNorm
  obtain ⟨a,b,ha,hb,hB⟩ := cNorm
  have memWc := outer_initial_sobolev_of_coordinate_tails q qTop
    (fun n => initialSoundPerturbation (u n)) (initialSoundPerturbation w) hWc stageC
    (fun l n hn => by
      obtain ⟨J,hRep,_⟩ := outer_initial_coordinate_L2_tail hz τ hτ q hq
        (fun n => initialSoundPerturbation (u n)) (fun n => (smooth n).2) C hC cRep cStep
        l n hn (orderedDerivative (l.map axis) (initialSoundPerturbation w)) (fun x => (limits l x).2)
      exact ⟨J,hRep⟩)
  obtain ⟨p,g,hp,hg,hDensity⟩ := density w hWc memWc rangeWc ha hb
  have hL : 0 ≤ Bv+δ := (norm_nonneg (G 0)).trans (hGnorm 0)
  have hSum : ∑ i : Fin 3, ‖G i‖^2 ≤ (3*(Bv+δ))^2 := calc
    _ ≤ ∑ _i : Fin 3, (Bv+δ)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hGnorm i) 2
    _ = 3*(Bv+δ)^2 := by simp
    _ ≤ _ := by nlinarith only [sq_nonneg (Bv+δ)]
  have hVel : Real.sqrt (∑ i, ‖G i‖^2) ≤ 3*(Bv+δ) :=
    (Real.sqrt_le_sqrt hSum).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num) hL))
  refine ⟨U,G,p,g,hU,hG,hp,hg,?_⟩
  calc
    _ ≤ 3*(Bv+δ)+K*(Bc+δ) :=
      add_le_add hVel (hDensity.trans (mul_le_mul_of_nonneg_left hB (zero_le_one.trans hK)))
    _ ≤ K*(3*(Bv+δ))+K*(Bc+δ) :=
      add_le_add (le_mul_of_one_le_left (mul_nonneg (by norm_num) hL) hK) le_rfl
    _ = K*(3*Bv+Bc+4*δ) := by ring

end ChaplyginBlowup.Acoustic
