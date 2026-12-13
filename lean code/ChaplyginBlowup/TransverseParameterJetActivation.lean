import ChaplyginBlowup.TransversePrescribedHistoryRestriction
import ChaplyginBlowup.FiniteL2AnchoredParameterJets

/-! At positive activation time the historical mean determines the history
bound. At zero activation the same ordered initial value is prescribed. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 7600000 in
theorem norm_restrictTrace_parameterJets_le_of_activation
    {T C K : ℝ} (hT : 0 ≤ T) (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {O : Set D} (hO : UniqueDiffOn ℝ O) {x : D} (hx : x ∈ O)
    (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E) (a : D → E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O) (ha : ContDiffOn ℝ ∞ a O)
    (hMean : 0 < (s:ℝ) → ∀ y ∈ O,
      totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W y))) = (s:ℝ) • a y)
    (hInitial : (s:ℝ) = 0 → ∀ y ∈ O, W y s = a y)
    (hRate : ∀ y ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (W y))
      ((traceClmApply T (A y) (W y)+g y) t) (Icc 0 T) (t:ℝ))
    (hHistory : 0 < (s:ℝ) → ∀ (u r : Trace (s:ℝ) E) (b : E),
      totalTimeIntegral s.property.1 (traceToLp s.property.1 u) = (s:ℝ) • b →
      (∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 u)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 (A x)) u+r) t) (Icc 0 (s:ℝ)) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp s.property.1 r‖)
    (m : ℕ) (d : ι → D) :
    let v (w : Fin m → ι) := d ∘ w
    let R (y : D) := traceClmApply T (A y-A x) (W y)+g y
    let wJet := finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m W O x (v w))
    let aJet := WithLp.toLp 2 (fun w : Fin m → ι => iteratedFDerivWithin ℝ m a O x (v w))
    let rJet := finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m R O x (v w))
    ‖restrictTrace s.property.2 wJet‖ ≤ max 1 C*‖aJet‖+K*‖traceToLp s.property.1 (restrictTrace s.property.2 rJet)‖ := by
  intro v R wJet aJet rJet
  obtain hS | hS := s.property.1.eq_or_lt
  · have h := (finiteL2Trace_anchored_parameterJets hT s hO A a g W hA ha hg hW
      (hInitial hS.symm) hRate hx m d).1
    change wJet s = aJet at h
    have hN : ‖restrictTrace s.property.2 wJet‖ ≤ ‖aJet‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg aJet)).mpr
      intro r
      have hr : (⟨r,r.property.1,r.property.2.trans s.property.2⟩ : Icc (0:ℝ) T) = s := by
        apply Subtype.ext
        exact le_antisymm r.property.2 (hS.symm.le.trans r.property.1)
      rw [restrictTrace_apply, hr, h]
    exact hN.trans ((le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg hK (norm_nonneg _))))
  · have h := norm_restrictTrace_historical_parameterJets_le_of_prescribedMean
      hS s.property.2 hC hK hO hx A W g a hA hW hg ha (hMean hS) hRate (hHistory hS) m d
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl)

end ChaplyginBlowup.TimeSobolev
