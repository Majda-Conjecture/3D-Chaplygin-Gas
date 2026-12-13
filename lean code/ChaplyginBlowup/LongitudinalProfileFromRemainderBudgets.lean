import ChaplyginBlowup.LongitudinalInverseMixedCylinder
import ChaplyginBlowup.LongitudinalProfileFromInverseSource

/-! Transfer the joint bounds on the two-component remainder to the same
zero-mean profile chosen by the transverse equation. The comparison
amplitude is evaluated only after taking the ordered derivative. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Angle

theorem longitudinalProfile_mixed_bounds_from_remainder {T p : ℝ} (ht : 0 < T) (hp : 0 < p)
    {K : Set Space} (hK : IsCompact K) (X Y m : SpaceTime → Space) (c : SpaceTime → ℝ)
    (R P : SoundProfile) (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ)
    (w : Space → ℝ) (hw : Continuous w) {amplitude : ℝ} (positive : 0 < amplitude)
    (H B D : List SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    let parts := derivativePartitions l
    let a (i : Fin parts.length) := (parts.get i).1
    let u (i : Fin parts.length) := (parts.get i).2
    let jet (i : Fin parts.length) := closedProfileAngleWord t (u i) (j-1) R
    let out := closedProfileAngleWord t l j P
    let C := max 1 (2*p)
    ContinuousOn X S → ContinuousOn Y S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ c S →
    (∀ s ∈ I, ∀ x, X (s,Y (s,x)) = x) →
    (∀ s ∈ I, ∀ y ∈ K, c (s,X (s,y)) ≠ 0 ∧ m (s,X (s,y)) ≠ 0) →
    ContDiffOn ℝ ∞ R Ω → (∀ z ∈ Ω, Y z.1 ∉ K → R z=0) → ContDiffOn ℝ ∞ P Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0) →
    (∀ z ∈ S, ∀ θ, HasDerivAt (fun s => P (z,s)) (-phaseAcousticInverse (c z) (m z) (R (z,θ))) θ) →
    (∀ i, 0 ≤ H (a i) ∧ ∀ x, Y (t,x) ∈ K → ‖orderedDerivativeWithin S (a i) b (t,x)‖ ≤ H (a i)) →
    (∀ i, (∀ y, ‖jet i y‖ ≤ amplitude*B (u i)) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • jet i y) 2 ν ≤ ENNReal.ofReal (amplitude*D (u i))) →
    (∀ y, ‖out y‖/amplitude ≤ C*∑ i, H (a i)*B (u i)) ∧
    eLpNorm (fun y : Space × ℝ => w y.1 • out y) 2 ν ≤
      ENNReal.ofReal amplitude*(ENNReal.ofReal C*∑ i, ENNReal.ofReal (H (a i))*ENNReal.ofReal (D (u i))) := by
  intro I S Ω ν b parts a u jet out C cX cY sm sc inv nz sR off sP normal rate geometry budgets
  let F (z : SpaceTime × ℝ) := -phaseAcousticInverse (c z.1) (m z.1) (R z)
  let U := closedProfileAngleWord t l (j-1) F
  let cap := ∑ i, H (a i)*(amplitude*B (u i))
  have source := inverseAcoustic_closed_word_cylinder ht hK X Y m c R t l (j-1) w hw ν H
    (fun d => amplitude*B d) (fun d => amplitude*D d) cX cY sm sc inv nz sR off geometry budgets
  have zero : 0 ≤ cap := (norm_nonneg (U (0,0))).trans (source.1 (0,0))
  have primitive := longitudinalProfile_closed_word_from_inverseSource isClosed_Icc (convex_Icc _ _)
    (uniqueDiffOn_Icc ht) hp w hw t l j c m R P zero sP normal rate source.1
  have bulk : eLpNorm (fun y : Space × ℝ => w y.1 • out y) 2 ν ≤ ENNReal.ofReal C *
      ∑ i, ENNReal.ofReal (H (a i))*ENNReal.ofReal (amplitude*D (u i)) :=
    primitive.2.1.trans (mul_le_mul_right source.2 _)
  have cap_eq : cap = amplitude*∑ i, H (a i)*B (u i) := by
    dsimp only [cap]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  refine ⟨fun y => (div_le_iff₀ positive).mpr ?_,?_⟩
  · have h : ‖out y‖ ≤ C*cap := primitive.1 y
    rw [cap_eq] at h
    calc
      _ ≤ _ := h
      _ = _ := by ring
  · refine bulk.trans_eq ?_
    simp_rw [ENNReal.ofReal_mul positive.le]
    rw [mul_left_comm (ENNReal.ofReal amplitude) (ENNReal.ofReal C)]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

end ChaplyginBlowup.Acoustic
