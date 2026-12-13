import ChaplyginBlowup.ProfileEulerianTimeRate
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The actual time jets of a jointly smooth label profile are jointly
smooth on the same closed slab, with within derivatives at its faces. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.Ray

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 8500000 in
theorem profile_timeJet_contDiffOn_closedSlab {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    {u : ℝ × D → E} (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ O)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × D => iteratedDerivWithin n (fun r => u (r,z.2)) (Icc 0 T) z.1)
      (Icc (0:ℝ) T ×ˢ O) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ O
  let J (k : ℕ) (z : ℝ × D) := iteratedDerivWithin k (fun r => u (r,z.2)) I z.1
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hI.prod hO.uniqueDiffOn
  change ContDiffOn ℝ ∞ (J n) S
  induction n with
  | zero => simpa only [J,iteratedDerivWithin_zero] using hu
  | succ k ih =>
    let L (z : ℝ × D) := fderivWithin ℝ (J k) S z (1,0)
    have hL : ContDiffOn ℝ ∞ L S := (ih.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const
    apply hL.congr
    rintro ⟨t,x⟩ ht
    have hD := ((ih.differentiableOn (by simp)) (t,x) ht).hasFDerivWithinAt
    have hPath : HasDerivWithinAt (fun r : ℝ => (r,x)) (1,0) I t :=
      (hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivWithinAt_const t I x)
    have hR := hD.comp_hasDerivWithinAt t hPath (show MapsTo (fun r => (r,x)) I S from fun r hr => ⟨hr,ht.2⟩)
    have hDeriv : derivWithin (fun r => J k (r,x)) I t = L (t,x) := hR.derivWithin (hI t ht.1)
    change iteratedDerivWithin (k+1) (fun r => u (r,x)) I t = L (t,x)
    rw [iteratedDerivWithin_succ]
    exact hDeriv

end ChaplyginBlowup.Ray
