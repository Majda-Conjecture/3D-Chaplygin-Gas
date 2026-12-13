import ChaplyginBlowup.CompletedPacketSpatialVelocityGradient
import ChaplyginBlowup.SoundProfileClosedStateCost

/-! Pay the non-principal spatial derivative of one specified finite
packet using the same common profile cost and the measured phase. -/

noncomputable section
open Set Finset ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 8000000 in
theorem ClosedSoundProfilePrefix.spatial_velocity_gradient_at_common_cost
    {T w R Peak freq M U Y : ℝ} {N : ℕ} {X normal a v : SpaceTime → Space} {K : Set Space}
    {φ c : SpaceTime → ℝ} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hN : 1 ≤ N) (hf : 1 ≤ freq) (amplitude : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (hU : 1 ≤ U) (peak : Peak ≤ Real.exp U) (cost : P.CommonCostBound U U)
    (phaseCost : M ≤ Real.exp U)
    (payment : 12*(Real.exp ((20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖)*U))^2 ≤ Y)
    (t : Icc (0:ℝ) T) (x : Space) :
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Z (z : SpaceTime) := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let ψ (y : Space) := φ (t,y)
    let m := fderiv ℝ ψ x
    let A := deriv f (freq*ψ x) • a (t,x)
    DifferentiableAt ℝ (fun y => v (t,y)) x → DifferentiableAt ℝ ψ x →
    DifferentiableAt ℝ f (freq*ψ x) → ‖m‖ ≤ M →
    ‖fderiv ℝ (fun y => (Z (t,y)).fst) x-fderiv ℝ (fun y => v (t,y)) x-m.smulRight A‖ ≤ Y/freq := by
  intro V Z ψ m A dv dψ df hm
  let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
  let B := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*DerivativeWeight.weight 1 P.A P.r
  let C := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let H := Real.exp (C*U)
  have hPeak := (amplitude ⟨0,le_rfl,hT.le⟩).1.le.trans (amplitude _).2
  obtain ⟨nonnegative,hB,hNB,_rest⟩ := P.stateCaps_le_exp_of_commonCost hU hPeak peak cost le_rfl
  have oneC : 1 ≤ C := by dsimp only [C]; linarith only [Nat.cast_nonneg (α := ℝ) N,norm_nonneg soundFibreEquiv.symm.toContinuousLinearMap]
  have expBound : Real.exp U ≤ H := Real.exp_le_exp.mpr (le_mul_of_one_le_left (zero_le_one.trans hU) oneC)
  have oneH : 1 ≤ H := (Real.one_le_exp (zero_le_one.trans hU)).trans expBound
  have card : ((Finset.Icc 2 N).card:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show (Finset.Icc 2 N).card ≤ N by simp only [Nat.card_Icc]; omega)
  have counted : ((Finset.Icc 2 N).card:ℝ)*B ≤ H := (mul_le_mul_of_nonneg_right card nonnegative).trans hNB
  have pair : (((Finset.Icc 2 N).card:ℝ)*B)*(1+M) ≤ H*(2*H) := mul_le_mul counted
    (by linarith only [oneH,phaseCost.trans expBound]) (add_nonneg zero_le_one ((norm_nonneg _).trans hm)) (Real.exp_nonneg _)
  have hB₂ : B ≤ H^2 := hB.trans (by simpa only [pow_two] using le_mul_of_one_le_right (Real.exp_nonneg _) oneH)
  have coefficient : 4*B+((Finset.Icc 2 N).card:ℝ)*((4*B)*(1+M)) ≤ Y := by
    apply le_trans _ payment
    change _ ≤ 12*H^2
    nlinarith only [pair,hB₂]
  have finite := P.spatial_velocity_gradient_remainder hT hN hf hPeak amplitude t x dv dψ df hm
  exact finite.trans ((mul_le_mul_of_nonneg_right coefficient (inv_nonneg.mpr (zero_le_one.trans hf))).trans_eq (div_eq_mul_inv _ _).symm)

end ChaplyginBlowup.Acoustic
