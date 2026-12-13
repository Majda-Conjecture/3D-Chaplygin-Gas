import ChaplyginBlowup.ProfileLagrangianSpatialBudgets

/-! The original spatial class pays the Lagrangian time recurrence.
The common constants are chosen before the finite time order. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight VectorPotential

set_option maxHeartbeats 7000000 in
/-- The actual maps and sound solution supply all finite time grades
with one spatial class and a logarithmic bound on the time factor. -/
theorem exists_lagrangian_total_budgets_of_spatial :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H r A : ℝ}, 0 < T → 1 ≤ H → 1 ≤ r → 0 ≤ A →
      ∀ (X Y v : SpaceTime → Space) (c : SpaceTime → ℝ),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
      ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S →
      (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
      (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      EqOn (soundResidual v c) 0 (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) →
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n (fun y => X (t,y)) x‖ ≤ H*weight n A r ∧
        ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ H*weight n A r) →
      ProfileMixedJetBound T v 0 A r H → ProfileMixedJetBound T c 0 A r H →
      ∃ D R B L : ℝ, 1 ≤ D ∧ 1 ≤ R ∧ 0 ≤ B ∧ 1 ≤ L ∧
        Real.log D+Real.log R+B+Real.log L ≤ C*(1+Real.log H+Real.log r+A) ∧
        ∀ N, let budget j := D*profileTimeFactor L j
          ProfileTotalJetBound T (velocityJacobian X) N 0 B R budget ∧
          ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 B R budget ∧
          ProfileTotalJetBound T (v ∘ flowLift X) N 0 B R budget ∧
          ProfileTotalJetBound T (c ∘ flowLift X) N 0 B R budget := by
  obtain ⟨Cs,hCs,shift⟩ := lemma_3_4
  let cShift := Cs*(2:ℝ)^16
  let Grad := (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Q := 1+9*(1+‖Grad‖+‖coordinateTrace‖)
  let C := 3*cShift+10+Real.log 3+Real.log Q
  have hcShift : 0 ≤ cShift := by dsimp only [cShift]; positivity
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  have hLogQ := Real.log_nonneg hQ
  have hLog3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro T H r A hT hH hr hA X Y v c I S hX hY hv hc hPath hYX hXY hSound hMaps hV hC
  let B := A+(1+A)
  let D := H*(r*Real.exp (cShift*(1+A)))
  let R := r*(H*r+2)*Real.exp B
  let L := 1+9*D^2*(1+‖Grad‖+‖coordinateTrace‖)
  let Ξ := 1+Real.log H+Real.log r+A
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hH
    (one_le_mul_of_one_le_of_one_le hr (Real.one_le_exp (by positivity)))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hHr : 0 ≤ H*r := mul_nonneg (zero_le_one.trans hH) (zero_le_one.trans hr)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hr (by linarith only [hHr])) (Real.one_le_exp hB)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hLogH := Real.log_nonneg hH
  have hLogr := Real.log_nonneg hr
  have hΞ : 1 ≤ Ξ := by dsimp only [Ξ]; linarith only [hLogH,hLogr,hA]
  have hPayD : Real.log D ≤ (cShift+1)*Ξ := by
    dsimp only [D]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]
    dsimp only [Ξ]
    nlinarith only [hA,mul_nonneg hcShift hLogH,mul_nonneg hcShift hLogr]
  have hPayB : B ≤ 2*Ξ := by dsimp only [B,Ξ]; linarith only [hLogH,hLogr]
  have hPayR : Real.log R ≤ (Real.log 3+4)*Ξ := by
    have hMul : 1 ≤ H*r := one_le_mul_of_one_le_of_one_le hH hr
    have hSmall : Real.log (H*r+2) ≤ Real.log 3+Real.log H+Real.log r := by
      rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity : H ≠ 0),
        ← Real.log_mul (by positivity : (3:ℝ)*H ≠ 0) (by positivity : r ≠ 0)]
      exact Real.log_le_log (by positivity) (by nlinarith only [hMul])
    dsimp only [R]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
      Real.log_mul (by positivity) (by positivity)]
    have hΞ3 := mul_le_mul_of_nonneg_left hΞ hLog3
    dsimp only [B,Ξ] at *
    nlinarith only [hSmall,hΞ3,hLogH,hLogr,hA]
  have hPayL : Real.log L ≤ Real.log Q+2*Real.log D := by
    have hSquare : 1 ≤ D^2 := one_le_pow₀ hD
    have hUpper : L ≤ Q*D^2 := by dsimp only [L,Q]; nlinarith only [hSquare]
    have h := Real.log_le_log (zero_lt_one.trans_le hL) hUpper
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hCost : Real.log D+Real.log R+B+Real.log L ≤ C*Ξ := by
    have hQΞ := mul_le_mul_of_nonneg_left hΞ hLogQ
    dsimp only [C]
    nlinarith only [hPayD,hPayR,hPayB,hPayL,hQΞ,hΞ]
  have hShift (n : ℕ) : weight (n+1) A r ≤
      (r*Real.exp (cShift*(1+A)))*weight n B r := by
    have h := (shift n 1 A 0 r 1 hA le_rfl hr zero_lt_one le_rfl).1
    have he : Cs*(1+A)*(2:ℝ)^16 = cShift*(1+A) := by dsimp only [cShift]; ring
    simpa only [Nat.cast_one,one_add_one_eq_two,one_mul,pow_one,inv_one,one_pow,mul_one,
      add_zero,zero_mul,Real.exp_zero,he,B] using h
  obtain ⟨hF,hG,hV',hC'⟩ := lagrangian_spatial_budgets X Y v c hH hr hA hcShift hShift
    hX hY hv hc hMaps hV hC
  exact ⟨D,R,B,L,hD,hR,hB,hL,hCost,
    profile_lagrangianTotalBudgets hT X Y v c hB (zero_le_one.trans hR) (zero_le_one.trans hD)
      hX hY hv hc hPath hYX hXY hSound hF hG hV' hC'⟩

end ChaplyginBlowup.Ray
