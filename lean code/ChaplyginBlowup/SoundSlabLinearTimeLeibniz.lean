import ChaplyginBlowup.ClosedSlabTimeLeibniz
import Mathlib.Algebra.BigOperators.Intervals

/-! Differentiating the forced symmetric equation in physical time on
the closed slab gives the recurrence for the positive time jets. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

private theorem orderedDerivativeWithin_finset_sum {X E ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set X} (hs : UniqueDiffOn ℝ s) (l : List X) (I : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ I, ContDiffOn ℝ ∞ (f i) s) :
    EqOn (orderedDerivativeWithin s l (fun z => ∑ i ∈ I, f i z))
      (fun z => ∑ i ∈ I, orderedDerivativeWithin s l (f i) z) s := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons d l ih =>
    intro z hz
    have hDiff (i : ι) (hi : i ∈ I) :=
      (orderedDerivativeWithin_contDiffOn hs (hf i hi) l).differentiableOn (by simp) z hz
    change fderivWithin ℝ (orderedDerivativeWithin s l (fun y => ∑ i ∈ I, f i y)) s z d = _
    rw [fderivWithin_congr' ih hz, fderivWithin_fun_sum (hs z hz) hDiff,
      ContinuousLinearMap.sum_apply]
    rfl

private theorem orderedDerivativeWithin_add {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set X} (hs : UniqueDiffOn ℝ s) (l : List X) {f g : X → E}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    EqOn (orderedDerivativeWithin s l (fun z => f z + g z))
      (fun z => orderedDerivativeWithin s l f z + orderedDerivativeWithin s l g z) s := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons d l ih =>
    intro z hz
    have hF := (orderedDerivativeWithin_contDiffOn hs hf l).differentiableOn (by simp) z hz
    have hG := (orderedDerivativeWithin_contDiffOn hs hg l).differentiableOn (by simp) z hz
    change fderivWithin ℝ (orderedDerivativeWithin s l (fun y => f y + g y)) s z d = _
    rw [fderivWithin_congr' ih hz,fderivWithin_fun_add (hs z hz) hF hG]
    rfl

set_option maxHeartbeats 7300000 in
theorem soundSlab_forced_timeLeibniz {T : ℝ} (hT : 0 < T) (n : ℕ)
    {Z U G : SpaceTime → AcousticFibre} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e (i : Fin 3) : SpaceTime := (0,axis i)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ G S →
    EqOn (fun z => fderivWithin ℝ U S z (1,0)) (fun z => G z +
      ∑ i : Fin 3, (soundPrincipal (axis i) (Z z) (fderivWithin ℝ U S z (e i)) +
        soundPrincipal (axis i) (U z) (fderivWithin ℝ Z S z (e i)))) S →
    EqOn (orderedDerivativeWithin S (d (n+1)) U) (fun z =>
      orderedDerivativeWithin S (d n) G z +
      ∑ i : Fin 3, ∑ j ∈ range (n+1), n.choose j •
        (soundPrincipal (axis i) (orderedDerivativeWithin S (d j) Z z)
          (fderivWithin ℝ (orderedDerivativeWithin S (d (n-j)) U) S z (e i)) +
        soundPrincipal (axis i) (orderedDerivativeWithin S (d (n-j)) U z)
          (fderivWithin ℝ (orderedDerivativeWithin S (d j) Z) S z (e i)))) S := by
  intro S d e hZ hU hG hEq z hz
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let B (i : Fin 3) (V W : SpaceTime → AcousticFibre) (z : SpaceTime) :=
    soundPrincipal (axis i) (V z) (fderivWithin ℝ W S z (e i))
  have hB (i : Fin 3) {V W : SpaceTime → AcousticFibre}
      (hV : ContDiffOn ℝ ∞ V S) (hW : ContDiffOn ℝ ∞ W S) : ContDiffOn ℝ ∞ (B i V W) S :=
    ((soundPrincipal (axis i)).contDiff.comp_contDiffOn hV).clm_apply
      (orderedDerivativeWithin_contDiffOn hs hW [e i])
  let F (i : Fin 3) (z : SpaceTime) := B i Z U z + B i U Z z
  have hF (i : Fin 3) : ContDiffOn ℝ ∞ (F i) S := (hB i hZ hU).add (hB i hU hZ)
  have hR : ContDiffOn ℝ ∞ (fun z => ∑ i : Fin 3, F i z) S :=
    ContDiffOn.sum (fun i _ => hF i)
  have hTime := (orderedDerivativeWithin_slab_directional hT (d n) (1,0) hU hz).symm
  change orderedDerivativeWithin S (d (n+1)) U z = _ at hTime
  calc
    _ = orderedDerivativeWithin S (d n) (fun y => fderivWithin ℝ U S y (1,0)) z := hTime
    _ = orderedDerivativeWithin S (d n) (fun y => G y + ∑ i : Fin 3, F i y) z :=
      orderedDerivativeWithin_congr_eqOn hEq (d n) hz
    _ = orderedDerivativeWithin S (d n) G z +
        ∑ i : Fin 3, orderedDerivativeWithin S (d n) (F i) z := by
      have hSum := orderedDerivativeWithin_finset_sum hs (d n) univ F (fun i _ => hF i) hz
      exact (orderedDerivativeWithin_add hs (d n) hG hR hz).trans
        (congrArg (orderedDerivativeWithin S (d n) G z + ·) hSum)
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro i _
      have hOne := soundSlab_principal_timeLeibniz hT n i hZ hU hz
      have hTwo := soundSlab_principal_timeLeibniz hT n i hU hZ hz
      let P (j k : ℕ) := soundPrincipal (axis i) (orderedDerivativeWithin S (d j) Z z)
        (fderivWithin ℝ (orderedDerivativeWithin S (d k) U) S z (e i))
      let Q (j k : ℕ) := soundPrincipal (axis i) (orderedDerivativeWithin S (d j) U z)
        (fderivWithin ℝ (orderedDerivativeWithin S (d k) Z) S z (e i))
      change orderedDerivativeWithin S (d n) (B i Z U) z =
        ∑ j ∈ range (n+1), n.choose j • P j (n-j) at hOne
      change orderedDerivativeWithin S (d n) (B i U Z) z =
        ∑ j ∈ range (n+1), n.choose j • Q j (n-j) at hTwo
      have hFlip : (∑ j ∈ range (n+1), n.choose j • Q j (n-j)) =
          ∑ j ∈ range (n+1), n.choose j • Q (n-j) j := by
        rw [← sum_range_reflect (fun j => n.choose j • Q j (n-j)) (n+1)]
        apply sum_congr rfl
        intro j hj
        have hle : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        have hsub : n - (n-j) = j := by omega
        simp only [Nat.add_sub_cancel, Nat.choose_symm hle, hsub]
      change orderedDerivativeWithin S (d n) (fun y => B i Z U y + B i U Z y) z =
        ∑ j ∈ range (n+1), n.choose j • (P j (n-j) + Q (n-j) j)
      calc
        _ = orderedDerivativeWithin S (d n) (B i Z U) z + orderedDerivativeWithin S (d n) (B i U Z) z :=
          orderedDerivativeWithin_add hs (d n) (hB i hZ hU) (hB i hU hZ) hz
        _ = (∑ j ∈ range (n+1), n.choose j • P j (n-j)) +
            ∑ j ∈ range (n+1), n.choose j • Q (n-j) j := congrArg₂ (· + ·) hOne (hTwo.trans hFlip)
        _ = _ := by simp only [nsmul_add,sum_add_distrib]

end ChaplyginBlowup.Acoustic
