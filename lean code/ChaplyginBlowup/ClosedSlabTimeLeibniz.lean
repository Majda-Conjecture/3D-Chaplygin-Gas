import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.SoundSymmetricEvolution
import Mathlib.Data.Nat.Choose.Sum

/-! Group the ordered Leibniz terms for repeated physical time derivatives
on the closed slab by their two derivative counts. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

private theorem derivativePartitions_replicate_sum {V E : Type*} [AddCommMonoid E]
    (e : V) (n : ℕ) (F : List V → List V → E) :
    ((derivativePartitions (List.replicate n e)).map (fun p => F p.1 p.2)).sum =
      ∑ p ∈ Finset.antidiagonal n, n.choose p.1 • F (List.replicate p.1 e) (List.replicate p.2 e) := by
  induction n generalizing F with
  | zero => simp [derivativePartitions]
  | succ n ih =>
    simp only [List.replicate_succ,derivativePartitions,List.map_append,List.sum_append,
      List.map_map,Function.comp_def]
    rw [ih (fun l r => F (e::l) r), ih (fun l r => F l (e::r))]
    simp only [← List.replicate_succ]
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j =>
      F (List.replicate i e) (List.replicate j e)) n, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hp).symm]

theorem orderedDerivativeWithin_slab_time_clm_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} (hT : 0 < T) (n : ℕ) {A : SpaceTime → E →L[ℝ] F} {U : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ A S → ContDiffOn ℝ ∞ U S →
    EqOn (orderedDerivativeWithin S (d n) (fun z => A z (U z))) (fun z =>
      ∑ j ∈ range (n+1), n.choose j •
        orderedDerivativeWithin S (d j) A z (orderedDerivativeWithin S (d (n-j)) U z)) S := by
  intro S d hA hU z hz
  have he := orderedDerivativeWithin_slab_clm_apply hT (d n) hA hU hz
  change orderedDerivativeWithin S (d n) (fun y => A y (U y)) z = _ at he ⊢
  rw [he]
  let F (l r : List SpaceTime) :=
    orderedDerivativeWithin S l A z (orderedDerivativeWithin S r U z)
  calc
    _ = ∑ p ∈ Finset.antidiagonal n, n.choose p.1 • F (d p.1) (d p.2) :=
      derivativePartitions_replicate_sum ((1,0):SpaceTime) n F
    _ = _ := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => n.choose j • F (d j) (d k)) n

set_option maxHeartbeats 4800000 in
theorem soundSlab_principal_timeLeibniz {T : ℝ} (hT : 0 < T)
    (n : ℕ) (i : Fin 3) {Z U : SpaceTime → AcousticFibre} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e : SpaceTime := (0,axis i)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ U S →
    EqOn (orderedDerivativeWithin S (d n) (fun z =>
        soundPrincipal (axis i) (Z z) (fderivWithin ℝ U S z e))) (fun z =>
      ∑ j ∈ range (n+1), n.choose j • soundPrincipal (axis i)
        (orderedDerivativeWithin S (d j) Z z)
        (fderivWithin ℝ (orderedDerivativeWithin S (d (n-j)) U) S z e)) S := by
  intro S d e hZ hU z hz
  let A := soundPrincipal (axis i)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hA : ContDiffOn ℝ ∞ (A ∘ Z) S := A.contDiff.comp_contDiffOn hZ
  have hX : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ U S y e) S :=
    orderedDerivativeWithin_contDiffOn hs hU [e]
  have he := orderedDerivativeWithin_slab_time_clm_apply hT n hA hX hz
  change orderedDerivativeWithin S (d n) (fun y =>
    soundPrincipal (axis i) (Z y) (fderivWithin ℝ U S y e)) z = _
  change orderedDerivativeWithin S (d n) (fun y =>
    A (Z y) (fderivWithin ℝ U S y e)) z = _ at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  have h₁ := orderedDerivativeWithin_map hs hZ A (d j) hz
  have h₂ := orderedDerivativeWithin_slab_directional hT (d (n-j)) e hU hz
  rw [h₁,h₂]
  rfl

end ChaplyginBlowup.Acoustic
