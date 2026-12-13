import ChaplyginBlowup.LinearEvolutionSlabTimeDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The binomial time recurrence for the actual linear amplitude on a
closed interval, retaining every derivative of the generator and force. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Pointwise
namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 15500000 in
theorem iteratedDerivWithin_clm_apply_eq_sum {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {B : ℝ → E →L[ℝ] F} {w : ℝ → E}
    (hB : ContDiffOn ℝ ∞ B I) (hw : ContDiffOn ℝ ∞ w I) (n : ℕ) :
    EqOn (iteratedDerivWithin n (fun t => B t (w t)) I)
      (fun t => ∑ j ∈ Finset.range (n+1), n.choose j •
        (iteratedDerivWithin j B I t) (iteratedDerivWithin (n-j) w I t)) I := by
  induction n generalizing B w with
  | zero => intro t ht; simp
  | succ n ih =>
    intro t ht
    have hBd : ContDiffOn ℝ ∞ (derivWithin B I) I := hB.derivWithin hI (m := ∞) (by simp)
    have hwd : ContDiffOn ℝ ∞ (derivWithin w I) I := hw.derivWithin hI (m := ∞) (by simp)
    let P (s : ℝ) := B s (derivWithin w I s)
    let Q (s : ℝ) := (derivWithin B I s) (w s)
    have hP : ContDiffOn ℝ ∞ P I := hB.clm_apply hwd
    have hQ : ContDiffOn ℝ ∞ Q I := hBd.clm_apply hw
    have hDiff : EqOn (derivWithin (fun s => B s (w s)) I) (P+Q) I := by
      intro s hs
      exact (derivWithin_clm_apply ((hB.differentiableOn (by simp)) s hs)
        ((hw.differentiableOn (by simp)) s hs)).trans (add_comm _ _)
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hDiff ht,
      iteratedDerivWithin_add ht hI (contDiffOn_infty.mp hP n t ht) (contDiffOn_infty.mp hQ n t ht)]
    change iteratedDerivWithin n P I t + iteratedDerivWithin n Q I t =
      ∑ j ∈ Finset.range (n+1+1), (n+1).choose j •
        (iteratedDerivWithin j B I t) (iteratedDerivWithin (n+1-j) w I t)
    have hFirst : iteratedDerivWithin n P I t = ∑ j ∈ Finset.range (n+1), n.choose j •
        (iteratedDerivWithin j B I t) (iteratedDerivWithin (n-j) (derivWithin w I) I t) := ih hB hwd ht
    have hSecond : iteratedDerivWithin n Q I t = ∑ j ∈ Finset.range (n+1), n.choose j •
        (iteratedDerivWithin j (derivWithin B I) I t) (iteratedDerivWithin (n-j) w I t) := ih hBd hw ht
    rw [hFirst,hSecond]
    conv_rhs => rw [Finset.sum_range_succ']
    conv_lhs => lhs; rw [Finset.sum_range_succ']
    simp only [Nat.choose_succ_succ',add_smul,Finset.sum_add_distrib]
    nth_rw 3 [Finset.sum_range_succ]
    have hj : ∀ j ∈ Finset.range n, 1 ≤ n-j := by simp; lia
    simp +contextual [← iteratedDerivWithin_succ', ← n.sub_sub, Nat.sub_add_cancel, hj]
    abel

set_option maxHeartbeats 12500000 in
theorem normalizedTransverse_timeDerivative_eq_binomial {T : ℝ} (hT : 0 < T)
    (B : Trace T (E →L[ℝ] E)) (f W : Trace T E)
    (hB : ContDiffOn ℝ ∞ (traceExtension hT.le B) (Icc 0 T))
    (hf : ContDiffOn ℝ ∞ (traceExtension hT.le f) (Icc 0 T))
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W)
      (B t (W t)+f t) (Icc 0 T) (t:ℝ)) :
    let I := Icc (0:ℝ) T
    let b := traceExtension hT.le B
    let g := traceExtension hT.le f
    let w := traceExtension hT.le W
    ∀ n : ℕ, EqOn (iteratedDerivWithin (n+1) w I)
      (fun t => iteratedDerivWithin n g I t +
        ∑ j ∈ Finset.range (n+1), n.choose j •
          (iteratedDerivWithin j b I t) (iteratedDerivWithin (n-j) w I t)) I := by
  intro I b g w n t ht
  obtain ⟨hw,hRates⟩ := EulerLinearDuhamel.Evolution.forcedTrace_timeDerivatives hT B f W hB hf hRate
  have hProd : ContDiffOn ℝ ∞ (fun s => b s (w s)) I := hB.clm_apply hw
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  rw [(hRates n).2 ht]
  change iteratedDerivWithin n ((fun s => b s (w s))+g) I t = _
  rw [iteratedDerivWithin_add ht hI (contDiffOn_infty.mp hProd n t ht) (contDiffOn_infty.mp hf n t ht),
    iteratedDerivWithin_clm_apply_eq_sum hI hB hw n ht,add_comm]

end ChaplyginBlowup.TimeSobolev
