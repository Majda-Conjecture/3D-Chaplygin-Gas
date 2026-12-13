import ChaplyginBlowup.FiniteL2TraceRestrictionJets
import ChaplyginBlowup.FiniteL2PrescribedHistoricalJets

/-! Apply the historical estimate to the restriction of the full solution.
The historical source is the same frozen force restricted in time. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
omit [CompleteSpace E] in
theorem hasDerivWithinAt_restrictTrace_forced {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    (A : Trace T (E →L[ℝ] E)) (W g : Trace T E)
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension (hS.trans hST) W)
      ((traceClmApply T A W+g) t) (Icc 0 T) (t:ℝ)) (r : Icc (0:ℝ) S) :
    HasDerivWithinAt (traceExtension hS (restrictTrace hST W))
      ((traceClmApply S (restrictTrace hST A) (restrictTrace hST W)+restrictTrace hST g) r)
      (Icc 0 S) (r:ℝ) := by
  let t : Icc (0:ℝ) T := ⟨r,r.property.1,r.property.2.trans hST⟩
  have h := (hRate t).mono (Icc_subset_Icc_right hST)
  have he (z : ℝ) (hz : z ∈ Icc 0 S) :
      traceExtension hS (restrictTrace hST W) z = traceExtension (hS.trans hST) W z := by
    unfold traceExtension
    rw [projIcc_of_mem hS hz, projIcc_of_mem (hS.trans hST) (Icc_subset_Icc_right hST hz)]
    rfl
  exact h.congr he (he r r.property)

set_option maxHeartbeats 7600000 in
theorem norm_restrictTrace_historical_parameterJets_le_of_prescribedMean
    {S T C K : ℝ} (hS : 0 < S) (hST : S ≤ T) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {O : Set D} (hO : UniqueDiffOn ℝ O) {x : D} (hx : x ∈ O)
    (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E) (a : D → E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O) (ha : ContDiffOn ℝ ∞ a O)
    (hMean : ∀ y ∈ O, totalTimeIntegral hS.le (traceToLp hS.le (restrictTrace hST (W y))) = S • a y)
    (hRate : ∀ y ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension (hS.le.trans hST) (W y))
      ((traceClmApply T (A y) (W y)+g y) t) (Icc 0 T) (t:ℝ))
    (hHistory : ∀ (u r : Trace S E) (b : E), totalTimeIntegral hS.le (traceToLp hS.le u) = S • b →
      (∀ t : Icc (0:ℝ) S, HasDerivWithinAt (traceExtension hS.le u)
        ((traceClmApply S (restrictTrace hST (A x)) u+r) t) (Icc 0 S) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp hS.le r‖)
    (m : ℕ) (d : ι → D) :
    let v (w : Fin m → ι) := d ∘ w
    let R (y : D) := traceClmApply T (A y-A x) (W y)+g y
    let wJet := finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m W O x (v w))
    let aJet := WithLp.toLp 2 (fun w : Fin m → ι => iteratedFDerivWithin ℝ m a O x (v w))
    let rJet := finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m R O x (v w))
    ‖restrictTrace hST wJet‖ ≤ C*‖aJet‖+K*‖traceToLp hS.le (restrictTrace hST rJet)‖ := by
  intro v R wJet aJet rJet
  let L : Trace T E →L[ℝ] Trace S E := restrictTrace hST
  let M : Trace T (E →L[ℝ] E) →L[ℝ] Trace S (E →L[ℝ] E) := restrictTrace hST
  have hM := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := Trace T (E →L[ℝ] E)) (F := Trace S (E →L[ℝ] E)) M
  have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Trace T E) (F := Trace S E) L
  have hA₀ : ContDiffOn ℝ ∞ (M ∘ A) O := hM.comp_contDiffOn hA
  have hW₀ : ContDiffOn ℝ ∞ (L ∘ W) O := hL.comp_contDiffOn hW
  have hg₀ : ContDiffOn ℝ ∞ (L ∘ g) O := hL.comp_contDiffOn hg
  have hRate₀ (y : D) (hy : y ∈ O) :=
    hasDerivWithinAt_restrictTrace_forced hS.le hST (A y) (W y) (g y) (hRate y hy)
  have hBase := norm_finiteL2Trace_historical_parameterJets_le_of_prescribedMean
    (D := D) (E := E) (ι := ι) hS hC hK hO (M ∘ A) (L ∘ g) (L ∘ W) a
  have hBound := hBase hA₀ hg₀ hW₀ ha hMean hRate₀ hx hHistory m d
  dsimp only [wJet, aJet, rJet, v, R]
  rw [restrictTrace_finiteL2Trace_parameterJets hST hO hx d W hW m,
    restrictTrace_finiteL2Trace_frozen_forcingJets hST hO hx d A W g hA hW hg m]
  exact hBound

end ChaplyginBlowup.TimeSobolev
