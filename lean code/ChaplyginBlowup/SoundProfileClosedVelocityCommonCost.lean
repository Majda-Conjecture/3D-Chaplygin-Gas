import ChaplyginBlowup.SoundProfileClosedStateCost
import ChaplyginBlowup.SoundProfileClosedVelocityLowBounds

/-! The same completed-prefix budget pays the small velocity tails,
leaving the leading fast derivative in the independent low parameter. -/

noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

/-- The actual finite tail coefficient is computed from the prefix.
The lifted-flow common gate also pays the two first-order small tails. -/
theorem ClosedSoundProfilePrefix.firstOrder_tailGate_of_commonCost
    {T w R Peak freq U UA F A Da Dφ : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp leading)
    (hf : 1 ≤ freq) (hU : 1 ≤ U) (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) (hAU : UA ≤ U)
    (hF : F ∈ Icc 0 (Real.exp U)) (hA : A ∈ Icc 0 (Real.exp U))
    (hDa : Da ∈ Icc 0 (Real.exp U)) (hDφ : Dφ ∈ Icc 0 (Real.exp U)) :
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bstate := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Ctail := ((Finset.Icc 2 N).card:ℝ)*Bstate
    let Cstate := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
    11*(Cstate*U) ≤ Real.log freq →
      0 ≤ Ctail ∧ F*A+F*Da+(5*Ctail)*(1+Dφ)+Ctail ≤ freq := by
  intro Bword Bstate Ctail Cstate hGate
  have caps := P.stateCaps_le_exp_of_commonCost hU hPeak hPeakU hCost hAU
  let E := Real.exp (Cstate*U)
  have count : ((Finset.Icc 2 N).card:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show (Finset.Icc 2 N).card ≤ N by simp only [Nat.card_Icc]; omega)
  have tail : 0 ≤ Ctail ∧ Ctail ≤ E :=
    ⟨mul_nonneg (Nat.cast_nonneg _) caps.1,
      (mul_le_mul_of_nonneg_right count caps.1).trans caps.2.2.1⟩
  have hCS : 20 ≤ Cstate := by
    dsimp only [Cstate]
    linarith only [Nat.cast_nonneg (α := ℝ) N,norm_nonneg soundFibreEquiv.symm.toContinuousLinearMap]
  have scale : U ≤ Cstate*U ∧ 20 ≤ Cstate*U :=
    ⟨le_mul_of_one_le_left (zero_le_one.trans hU) ((by norm_num : (1:ℝ) ≤ 20).trans hCS),
      hCS.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 20).trans hCS) hU)⟩
  have hE : 13 ≤ E := by linarith only [Real.add_one_le_exp (Cstate*U),scale.2]
  have lift {x : ℝ} (hx : x ≤ Real.exp U) : x ≤ E := hx.trans (Real.exp_le_exp.mpr scale.1)
  have polynomial : F*A+F*Da+(5*Ctail)*(1+Dφ)+Ctail ≤ 13*E^2 := calc
    _ ≤ E*E+E*E+(5*E)*(1+E)+E := add_le_add (add_le_add
      (add_le_add (mul_le_mul (lift hF.2) (lift hA.2) hA.1 (Real.exp_nonneg _))
        (mul_le_mul (lift hF.2) (lift hDa.2) hDa.1 (Real.exp_nonneg _)))
      (mul_le_mul (mul_le_mul_of_nonneg_left tail.2 (by norm_num : (0:ℝ) ≤ 5))
        (add_le_add le_rfl (lift hDφ.2)) (add_nonneg zero_le_one hDφ.1)
        (mul_nonneg (by norm_num) (Real.exp_nonneg _)))) tail.2
    _ ≤ _ := by
      nlinarith only [mul_nonneg (show 0 ≤ E from Real.exp_nonneg _)
        (show 0 ≤ E-1 by linarith only [hE])]
  exact ⟨tail.1,polynomial.trans (calc
    _ ≤ E*E^2 := mul_le_mul_of_nonneg_right hE (sq_nonneg E)
    _ = Real.exp (3*(Cstate*U)) := by
      dsimp only [E]
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (11*(Cstate*U)) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 11) (zero_le_one.trans (hU.trans scale.1)))
    _ ≤ freq := (Real.exp_le_exp.mpr hGate).trans_eq (Real.exp_log (zero_lt_one.trans_le hf)))⟩

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 16000000 in
/-- The common completed-prefix gate supplies the small velocity tail.
The low parameter still uses only the parent and leading fast derivative. -/
theorem ClosedSoundProfilePrefix.closedRepresentative_velocity_lowParameter_of_commonCost
    {Pparent E zScale Y : ℝ} (hP : 2 ≤ Pparent) (hE : 0 ≤ E) (hScale : 1 ≤ zScale)
    (hParentExp : Pparent ≤ Real.exp (E*zScale))
    (hRadiusPay : Real.exp (276*(2*E+2)*zScale) ≤ Y)
    {T w R Peak freq A Da Dφ F F₁ Ξ ΞA : ℝ} {N : ℕ}
    {X normal a v₀ : SpaceTime → Space} {K : Set Space} {c₀ φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v₀ z,c₀ z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hN : 2 ≤ N) (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (hΞ : 1 ≤ Ξ) (hPeakΞ : Peak ≤ Real.exp Ξ)
    (hCost : P.CommonCostBound Ξ ΞA) (hΞA : ΞA ≤ Ξ)
    (hFcost : F ∈ Icc 0 (Real.exp Ξ)) (hAcost : A ∈ Icc 0 (Real.exp Ξ))
    (hDacost : Da ∈ Icc 0 (Real.exp Ξ)) (hDφcost : Dφ ∈ Icc 0 (Real.exp Ξ)) :
    let P₀ := 4*max (Pparent^2) (Real.exp (E*zScale))
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let Cstate := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
    ContDiffOn ℝ ∞ v₀ S → ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ θ, |f θ| ≤ F ∧ |deriv f θ| ≤ F₁) →
    (∀ z ∈ O, ‖a z‖ ≤ A ∧ ‖fderiv ℝ a z‖ ≤ Da ∧ ‖fderiv ℝ φ z‖ ≤ Dφ) →
    (∀ z ∈ O, ‖v₀ z‖ ≤ Pparent ∧ ‖velocityJacobian v₀ z‖ ≤ Pparent) →
    F₁*A*Dφ ≤ Real.exp (E*zScale) →
    11*(Cstate*Ξ) ≤ Real.log freq →
    ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ U) S →
    2 ≤ P₀ ∧ Pparent ≤ P₀ ∧ Pparent^2 ≤ P₀ ∧ P₀^276 ≤ Y ∧
      ∀ z ∈ S, ‖v z‖+1 ≤ P₀ ∧ ‖velocityJacobian v z‖+1 ≤ P₀ := by
  intro P₀ S O V U Cstate hOld hA hφ hAngle hF hLeading hParent hFast hGate v hv hAgree
  have tailGate := P.firstOrder_tailGate_of_commonCost hf hΞ hPeak hPeakΞ hCost hΞA
    hFcost hAcost hDacost hDφcost hGate
  exact P.closedRepresentative_velocity_lowParameter hP hE hScale hParentExp hRadiusPay
    hN hT hf hPeak hAmp hOld hA hφ hAngle hF hLeading hParent hFast tailGate.2 v hv hAgree

end ChaplyginBlowup.Acoustic
