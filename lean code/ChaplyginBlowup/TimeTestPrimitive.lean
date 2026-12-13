import ChaplyginBlowup.TimeSobolevSpace
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A compactly supported primitive of a zero-mean time test. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Distributions Interval

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Every smooth time test of zero integral is the derivative of a smooth
time test supported in the same open interval. -/
theorem exists_test_deriv_of_integral_zero {T : ℝ} (hT : 0 < T)
    (φ : 𝓓(timeInterior T, E)) (hzero : (∫ t, φ t) = 0) :
    ∃ ψ : 𝓓(timeInterior T, E), ∀ t, deriv (ψ : ℝ → E) t = φ t := by
  obtain ⟨a, b, ha, hab, hb, hsupp⟩ := testPath_interior_support hT φ
  let F (t : ℝ) := ∫ t' in 0..t, φ t'
  have hc : Continuous (φ : ℝ → E) := φ.contDiff.continuous
  have hd (t : ℝ) : HasDerivAt F (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  have hderiv : deriv F = φ := funext fun t => (hd t).deriv
  have hF : ContDiff ℝ (∞ : ℕ∞ω) F := by
    rw [show (∞ : ℕ∞ω) = (∞ : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv, hderiv]
    refine ⟨fun t => (hd t).differentiableAt, ?_, φ.contDiff⟩
    simp
  have hvanish (t : ℝ) : t ≤ a ∨ b ≤ t → F t = 0 := by
    intro ht
    rcases ht with ht | ht
    · have hz : EqOn (φ : ℝ → E) (fun _ => 0) (uIcc 0 t) :=
        fun s hs => hsupp s (Or.inl <| hs.2.trans (max_le ha.le ht))
      change (∫ x in 0..t, φ x) = 0
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    · have hs : Function.support (φ : ℝ → E) ⊆ Ioc 0 t := by
        intro s hs
        refine ⟨ha.trans (lt_of_not_ge ?_), le_of_not_gt ?_⟩
        · intro hsa
          exact hs (hsupp s (Or.inl hsa))
        · intro hts
          exact hs (hsupp s (Or.inr (ht.trans hts.le)))
      change (∫ x in 0..t, φ x) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset hs, hzero]
  have hsub : tsupport F ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    refine ⟨le_of_not_gt ?_, le_of_not_gt ?_⟩
    · intro h
      exact ht (hvanish t (Or.inl h.le))
    · intro h
      exact ht (hvanish t (Or.inr h.le))
  let ψ : 𝓓(timeInterior T, E) :=
    ⟨F, hF, isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hsub,
      hsub.trans (Icc_subset_Ioo ha hb)⟩
  exact ⟨ψ, fun t => congrFun hderiv t⟩

end ChaplyginBlowup.TimeSobolev
