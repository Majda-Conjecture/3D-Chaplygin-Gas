import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.SoundProfileFirstAcousticSoundReadout

/-! Split the actual finite sound field into its unchanged parent, the
literal first acoustic term and the true slower remainder. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 7000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_sound_split
    {T w R freq : ℝ} {N : ℕ} (hN : 2 ≤ N) {X normal a : SpaceTime → Space} {K : Set Space}
    {v : SpaceTime → Space} {c φ : SpaceTime → ℝ} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • a z.1,0))) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let b (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫/(c z*‖normal z‖^2)
    let tail (z : SpaceTime) := (freq^2)⁻¹*(P.mean 2 z).snd+
      ∑ i ∈ Finset.Icc 3 N, (freq⁻¹)^i*(V i (phaseGraph freq φ z)).snd
    (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = b z*normalizedPrimitive (2*Real.pi) f β) →
    EqOn (fun z => (U z).snd) (fun z => c z+(freq^2)⁻¹*(b z*normalizedPrimitive (2*Real.pi) f (freq*φ z))+tail z) S ∧
    (N=2 → tail = 0) := by
  intro I S V U b tail hP₂
  have hIndices : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hOne : (1:ℕ) ∉ insert 2 (Finset.Icc 3 N) := by simp [Finset.mem_Icc]
  have hTwo : (2:ℕ) ∉ Finset.Icc 3 N := by simp [Finset.mem_Icc]
  refine ⟨?_,?_⟩
  · intro z hz
    let F (i : ℕ) := (freq⁻¹)^i • V i (phaseGraph freq φ z)
    have hSum : (∑ i ∈ Finset.Icc 1 N, F i).snd = ∑ i ∈ Finset.Icc 1 N, (F i).snd :=
      map_sum (snd ℝ Space ℝ) _ _
    have hLeading : (V 1 (phaseGraph freq φ z)).snd = 0 := by
      change (P.mean 1 z+P.oscillation 1 (phaseGraph freq φ z)).snd = 0
      rw [P.mean_first_zero,P.first_eq]
      simp only [Pi.zero_apply,zero_add]
    have hAudible : (V 2 (phaseGraph freq φ z)).snd =
        (P.mean 2 z).snd + b z*normalizedPrimitive (2*Real.pi) f (freq*φ z) := by
      change (P.mean 2 z).snd+(P.oscillation 2 (z,freq*φ z)).snd = _
      rw [hP₂ z hz]
    change c z+(∑ i ∈ Finset.Icc 1 N, F i).snd = _
    rw [hSum,hIndices,sum_insert hOne,sum_insert hTwo]
    simp only [F,Prod.smul_snd,smul_eq_mul,hLeading,mul_zero,zero_add,hAudible,inv_pow,tail]
    ring
  · intro h₂
    subst N
    funext z
    have hEmpty : Finset.Icc (3:ℕ) 2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := Finset.mem_Icc.mp hi
      omega
    simp only [tail,P.mean_incoming_zero,Pi.zero_apply,Prod.snd_zero,hEmpty,sum_empty,mul_zero,add_zero]

end ChaplyginBlowup.Acoustic
