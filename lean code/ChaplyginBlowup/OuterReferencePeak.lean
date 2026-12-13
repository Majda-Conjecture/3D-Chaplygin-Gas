import ChaplyginBlowup.OuterReferenceEuler
import ChaplyginBlowup.OuterPeakReadout
import ChaplyginBlowup.OuterCentralShear
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! Carry the central rank-one shear of an exact stage to the velocity of
the constructed reference limit using its three first spatial columns. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem outerReferenceFlow_velocity_axis {T t : ℝ} {x : Space} (ht : t ∈ Ico 0 T)
    (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hD : HasFDerivWithinAt (Z []) (soundJetDifferential [] (fun w => Z w (t,x)))
      (Ico 0 T ×ˢ (univ : Set Space)) (t,x)) (i : Fin 3) :
    fderiv ℝ ((outerReferenceFlow (Z [])).v t) x (axis i) = (Z [i] (t,x)).snd := by
  have h := hD.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
    (Eventually.of_forall fun _ => ⟨ht,mem_univ _⟩)
  have hv := (WithLp.sndL 2 ℝ ℝ Space).hasFDerivAt.comp x h
  change fderiv ℝ ((WithLp.sndL 2 ℝ ℝ Space) ∘ Z [] ∘ Prod.mk t) x (axis i) = _
  rw [hv.fderiv]
  change (soundJetDifferential [] (fun w => Z w (t,x)) (0,axis i)).snd = _
  rw [outer_sound_derivative_axis]

/-- The uniform first-derivative tail controls the physical curl. The
constant is absolute and independent of the layer index and Mach number. -/
theorem outerReferenceFlow_curl_error {T t b : ℝ} {x : Space} (ht : t ∈ Ico 0 T)
    (Z : List (Fin 3) → SpaceTime → AcousticFibre) (v : Space → Space)
    (hD : HasFDerivWithinAt (Z []) (soundJetDifferential [] (fun w => Z w (t,x)))
      (Ico 0 T ×ˢ (univ : Set Space)) (t,x))
    (hColumns : ∀ i : Fin 3, ‖(Z [i] (t,x)).snd-fderiv ℝ v x (axis i)‖ ≤ b) :
    ‖curl ((outerReferenceFlow (Z [])).v t) x-curl v x‖ ≤ 12*b := by
  let A := fderiv ℝ ((outerReferenceFlow (Z [])).v t) x-fderiv ℝ v x
  have hA : ‖A‖ ≤ 3*b := (opNorm_le_sum_axis A).trans (calc
    _ ≤ ∑ _i : Fin 3, b := Finset.sum_le_sum fun i _ => by
      simpa only [A,sub_apply,outerReferenceFlow_velocity_axis ht Z hD i] using hColumns i
    _ = _ := by simp)
  have hEq : curl ((outerReferenceFlow (Z [])).v t) x-curl v x = curl A 0 := by
    simp only [curl,ContinuousLinearMap.fderiv]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [A,sub_apply,PiLp.sub_apply] <;> ring
  rw [hEq]
  exact (linearCurl_norm_le A).trans ((mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

/-- The retained peak from the manuscript's actual central gradient
decomposition. The only loss from later layers is the first-jet tail. -/
theorem outerReferenceFlow_retains_central_shear {T t μ a b : ℝ} (ht : t ∈ Ico 0 T)
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (v : Space → Space) (p q : Space) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p,q⟫ = 0)
    (B E : Space →L[ℝ] Space) (hShear : fderiv ℝ v 0 = μ • (B+a • (innerSL ℝ p).smulRight q+E))
    (hD : HasFDerivWithinAt (Z []) (soundJetDifferential [] (fun w => Z w (t,0)))
      (Ico 0 T ×ˢ (univ : Set Space)) (t,0))
    (hColumns : ∀ i : Fin 3, ‖(Z [i] (t,0)).snd-fderiv ℝ v 0 (axis i)‖ ≤ b) :
    μ*(a-4*‖B‖-4*‖E‖)-12*b ≤ ‖curl ((outerReferenceFlow (Z [])).v t) 0‖ := by
  have hPeak := outer_curl_lowerBound_of_rankOne hμ ha p q hp hq hpq B E hShear
  have hDiff := outerReferenceFlow_curl_error ht Z v hD hColumns
  have hNorm := norm_sub_norm_le (curl v 0) (curl ((outerReferenceFlow (Z [])).v t) 0)
  rw [norm_sub_rev] at hNorm
  linarith only [hPeak,hDiff,hNorm]

end ChaplyginBlowup.Acoustic
