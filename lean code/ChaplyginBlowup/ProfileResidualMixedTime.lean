import ChaplyginBlowup.SoundProfileForceRegularity

/-! The low-order cancellation is an exact factorization on the physical
phase graph. Time derivatives of that same residual can be taken inside
the periodic profile after dividing by the frequency in each time slot. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

def normalizedProfileRemainder (N : ℕ) (r : ℝ) (Z : SpaceTime → SoundState)
    (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) : SoundProfile :=
  fun w => ∑ k ∈ Finset.Icc N (2*N), r^(k-N) • soundProfileCoefficient N k Z φ V w

theorem normalizedProfileRemainder_regular {O : Set SpaceTime} (hO : IsOpen O)
    {p : ℝ} (N : ℕ) (r : ℝ)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) (O ×ˢ (univ : Set ℝ)))
    (hPer : ∀ j ∈ Finset.Icc 1 N, ∀ z ∈ O, Function.Periodic (fun s => V j (z,s)) p) :
    let F := normalizedProfileRemainder N r Z φ V
    ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ)) ∧
      ∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) p := by
  intro F
  refine ⟨ContDiffOn.sum (fun k _ =>
    (soundProfileCoefficient_contDiffOn hO N k hZ hφ hV).const_smul _),?_⟩
  intro z hz θ
  apply sum_congr rfl
  intro k _
  have he := soundProfileCoefficient_periodic hO N k Z φ hPer hz θ
  change soundProfileCoefficient N k Z φ V (z,θ+p) = soundProfileCoefficient N k Z φ V (z,θ) at he
  exact congrArg (fun W : SoundState => r^(k-N) • W) he

theorem soundResidual_eqOn_normalizedProfile {O : Set SpaceTime} (hO : IsOpen O)
    (N : ℕ) {freq : ℝ} (hf : freq ≠ 0)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ 1 Z O) (hφ : ContDiffOn ℝ 1 φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ 1 (V j) (O ×ˢ (univ : Set ℝ)))
    (hCancel : ∀ k < N, EqOn (soundProfileCoefficient N k Z φ V) 0 (O ×ˢ (univ : Set ℝ))) :
    let U (z : SpaceTime) := Z z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let R (z : SpaceTime) := soundResidual (fun w => (U w).fst) (fun w => (U w).snd) z -
      soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z
    EqOn R (fun z => (freq⁻¹)^N • normalizedProfileRemainder N freq⁻¹ Z φ V (phaseGraph freq φ z)) O := by
  intro U R z hz
  let J := range (2*N+1)
  let K := Finset.Icc N (2*N)
  let C (n : ℕ) := soundProfileCoefficient N n Z φ V (phaseGraph freq φ z)
  have hK : K ⊆ J := fun k hk => mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have hSum : (∑ k ∈ K, (freq⁻¹)^k • C k) = ∑ k ∈ J, (freq⁻¹)^k • C k := by
    apply sum_subset hK
    intro k hk hnk
    have hk' : k < N := by
      have h := mem_range.mp hk
      by_contra! hnot
      exact hnk (Finset.mem_Icc.mpr ⟨hnot,by omega⟩)
    have hC : C k = 0 := hCancel k hk' ⟨hz,mem_univ _⟩
    rw [hC,smul_zero]
  have hEq := soundResidual_eqOn_profilePowers hO N hf hZ hφ hV hz
  change soundResidual (fun w => (U w).fst) (fun w => (U w).snd) z =
    soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z + ∑ k ∈ J, (freq⁻¹)^k • C k at hEq
  change R z = (freq⁻¹)^N • ∑ k ∈ K, (freq⁻¹)^(k-N) • C k
  rw [show R z = _ from congrArg
     (fun x => x - soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z) hEq,
    add_sub_cancel_left,← hSum,Finset.smul_sum]
  apply sum_congr rfl
  intro k hk
  rw [smul_smul,← pow_add,Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1]

private theorem orderedDerivative_const_smul_on {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set X} (hO : IsOpen O)
    (ds : List X) {F : X → E} (hF : ContDiffOn ℝ ∞ F O) (c : ℝ) :
    EqOn (orderedDerivative ds (fun z => c • F z)) (fun z => c • orderedDerivative ds F z) O := by
  induction ds with
  | nil => intro _ _; rfl
  | cons d ds ih =>
    intro z hz
    have h := directional_congr hO d ih hz
    have hd : DifferentiableAt ℝ (orderedDerivative ds F) z :=
      ((orderedDerivative_contDiffOn hO ds hF).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hD := (hd.hasFDerivAt.const_smul c).fderiv
    rw [orderedDerivative,h,orderedDerivative]
    change fderiv ℝ (c • orderedDerivative ds F) z d = c • fderiv ℝ (orderedDerivative ds F) z d
    rw [hD,smul_apply]

set_option maxHeartbeats 12500000 in
theorem soundResidual_eqOn_scaledTimeProfile {O : Set SpaceTime} (hO : IsOpen O)
    (N q : ℕ) {freq : ℝ} (hf : freq ≠ 0)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) (O ×ˢ (univ : Set ℝ)))
    (hCancel : ∀ k < N, EqOn (soundProfileCoefficient N k Z φ V) 0 (O ×ˢ (univ : Set ℝ))) :
    let U (z : SpaceTime) := Z z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let R (z : SpaceTime) := soundResidual (fun w => (U w).fst) (fun w => (U w).snd) z -
      soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z
    let F := normalizedProfileRemainder N freq⁻¹ Z φ V
    let P := ((phaseScaledTimeOperator freq⁻¹ φ)^[q]) F
    EqOn (fun z => (freq⁻¹)^q • orderedDerivative (List.replicate q ((1,0):SpaceTime)) R z)
      (fun z => (freq⁻¹)^N • P (phaseGraph freq φ z)) O := by
  intro U R F P z hz
  let ds := List.replicate q ((1,0):SpaceTime)
  let G := phaseGraph freq φ
  have hG : ContDiffOn ℝ ∞ G O := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hMap : MapsTo G O (O ×ˢ (univ : Set ℝ)) := fun _ hw => ⟨hw,mem_univ _⟩
  have hF : ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ)) :=
    ContDiffOn.sum (fun k _ => (soundProfileCoefficient_contDiffOn hO N k hZ hφ hV).const_smul _)
  have hEq : EqOn R (fun y => (freq⁻¹)^N • (F ∘ G) y) O :=
    soundResidual_eqOn_normalizedProfile hO N hf
      (hZ.of_le (by simp)) (hφ.of_le (by simp)) (fun j hj => (hV j hj).of_le (by simp)) hCancel
  have h₁ := orderedDerivative_congr hO ds hEq hz
  have h₂ := orderedDerivative_const_smul_on hO ds (hF.comp hG hMap) ((freq⁻¹)^N) hz
  have h₃ := phaseScaledTimeIterate_eval hO hf hφ hF q hz
  change (freq⁻¹)^q • orderedDerivative ds R z = (freq⁻¹)^N • P (G z)
  rw [h₁,h₂,smul_comm]
  exact congrArg ((freq⁻¹)^N • ·) h₃

end ChaplyginBlowup.Acoustic
