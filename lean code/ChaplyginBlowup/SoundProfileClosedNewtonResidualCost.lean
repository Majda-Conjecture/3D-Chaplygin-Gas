import ChaplyginBlowup.SoundProfileClosedNewtonResidualCaps
import ChaplyginBlowup.SoundProfileCompletedGraphCommonCost

/-! The actual residual caps of a completed prefix inherit its common
logarithmic cost. The finite-level cost stays in the frequency threshold. -/

noncomputable section
open Set Finset ContinuousLinearMap
namespace ChaplyginBlowup.DerivativeWeight

/-- At a fixed order, the original derivative weight has an explicit
exponential cost under the same parameter and radius bounds. -/
theorem weight_le_exp_of_parameter_bounds {A r U : ℝ}
    (hU : 1 ≤ U) (hA : A ≤ U) (hr : 0 ≤ r) (hRadius : r ≤ Real.exp U) (m : ℕ) :
    weight m A r ≤ Real.exp (((m:ℝ)+(m.factorial:ℝ)^2+(m:ℝ)^16)*U) := by
  have radius : r^m ≤ Real.exp ((m:ℝ)*U) :=
    (pow_le_pow_left₀ hr hRadius m).trans_eq (Real.exp_nat_mul U m).symm
  have factorial : (m.factorial:ℝ)^2 ≤ Real.exp ((m.factorial:ℝ)^2*U) :=
    (le_mul_of_one_le_right (sq_nonneg (m.factorial:ℝ)) hU).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc
    _ ≤ Real.exp ((m:ℝ)*U)*Real.exp ((m.factorial:ℝ)^2*U)*Real.exp (U*(m:ℝ)^16) :=
      mul_le_mul (mul_le_mul radius factorial (sq_nonneg _) (Real.exp_nonneg _))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (pow_nonneg (Nat.cast_nonneg _) _)))
        (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

end ChaplyginBlowup.DerivativeWeight

namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

/-- These are the caps already read from the same normalized remainder.
Their logarithmic cost depends on the completed level, before frequency selection. -/
theorem ClosedSoundProfilePrefix.newtonResidualCaps_le_exp_of_commonCost
    {T a R Peak U UA : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hU : 1 ≤ U) (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) (hAU : UA ≤ U)
    (C B Hparent : ℕ → ℝ)
    (hCB : ∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U))
    (hParent : ∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) :
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ range 4, Sc j)+(∑ j ∈ range 3, |Rc j|)
    let Ls := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Lv := (fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Cmass := ‖Ls‖*(HC*weight 1 P.A P.r)
    let Cmom := ‖Lv‖*(4*(HC*weight 2 P.A P.r))
    let Ccost := 67000+3*((N:ℝ)+1)+‖Ls‖+‖Lv‖
    0 ≤ Cmass ∧ 0 ≤ Cmom ∧
      Cmass ≤ Real.exp (Ccost*U) ∧ Cmom ≤ Real.exp (Ccost*U) ∧
      ∀ {freq : ℝ}, 1 ≤ freq → 4*Ccost*U ≤ Real.log freq →
        let Y := Real.exp (Real.log freq/4)
        1 ≤ Y ∧ Y^4 = freq ∧ Cmass ≤ Y ∧ Cmom ≤ Y := by
  intro wt Sc Rc HC Ls Lv Cmass Cmom Ccost
  have residual := P.stateAndResidualCost_le_exp hU hPeak hPeakU C B Hparent hCB hParent
    (fun i hi j _ => hCost.2.2 i (Finset.mem_Icc.mp hi).2 j)
  have weightCap (m : ℕ) := weight_le_exp_of_parameter_bounds hU
    ((le_add_of_nonneg_left zero_le_one).trans (hCost.1.trans hAU))
    (zero_le_one.trans P.radius_one_le) hCost.2.1 m
  have fixedWeights : weight 1 P.A P.r ≤ Real.exp (3*U) ∧
      weight 2 P.A P.r ≤ Real.exp (65542*U) := by
    constructor
    · convert weightCap 1 using 1; norm_num
    · convert weightCap 2 using 1; norm_num
  have weightNonneg (m : ℕ) : 0 ≤ weight m P.A P.r := by
    have hr := zero_le_one.trans P.radius_one_le
    dsimp only [weight]
    positivity
  have constantCap {c : ℝ} (hc : 0 ≤ c) : c ≤ Real.exp (c*U) :=
    (le_mul_of_one_le_right hc hU).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have massCap : Cmass ≤ Real.exp (Ccost*U) := calc
    _ ≤ Real.exp (‖Ls‖*U)*(Real.exp ((1020+3*((N:ℝ)+1))*U)*Real.exp (3*U)) :=
      mul_le_mul (constantCap (norm_nonneg _))
        (mul_le_mul residual.2 fixedWeights.1 (weightNonneg 1) (Real.exp_nonneg _))
        (mul_nonneg residual.1 (weightNonneg 1)) (Real.exp_nonneg _)
    _ = Real.exp ((‖Ls‖+(1020+3*((N:ℝ)+1))+3)*U) := by
      rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by dsimp only [Ccost]; linarith only [norm_nonneg Lv]) (zero_le_one.trans hU))
  have momentumCap : Cmom ≤ Real.exp (Ccost*U) := calc
    _ ≤ Real.exp (‖Lv‖*U)*(Real.exp (4*U)*
        (Real.exp ((1020+3*((N:ℝ)+1))*U)*Real.exp (65542*U))) :=
      mul_le_mul (constantCap (norm_nonneg _))
        (mul_le_mul (constantCap (by norm_num : (0:ℝ) ≤ 4))
          (mul_le_mul residual.2 fixedWeights.2 (weightNonneg 2) (Real.exp_nonneg _))
          (mul_nonneg residual.1 (weightNonneg 2)) (Real.exp_nonneg _))
        (mul_nonneg (by norm_num) (mul_nonneg residual.1 (weightNonneg 2))) (Real.exp_nonneg _)
    _ = Real.exp ((‖Lv‖+4+(1020+3*((N:ℝ)+1))+65542)*U) := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by dsimp only [Ccost]; linarith only [norm_nonneg Ls]) (zero_le_one.trans hU))
  refine ⟨mul_nonneg (norm_nonneg _) (mul_nonneg residual.1 (weightNonneg 1)),
    mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg residual.1 (weightNonneg 2))),
    massCap,momentumCap,?_⟩
  intro freq hf hPay Y
  have paid : Real.exp (Ccost*U) ≤ Y :=
    Real.exp_le_exp.mpr (by linarith only [hPay])
  exact ⟨Real.one_le_exp (div_nonneg (Real.log_nonneg hf) (by norm_num)),
    ((Real.exp_nat_mul (Real.log freq/4) 4).symm.trans
      (congrArg Real.exp (show (4:ℝ)*(Real.log freq/4) = Real.log freq by ring))).trans
      (Real.exp_log (zero_lt_one.trans_le hf)),massCap.trans paid,momentumCap.trans paid⟩

end ChaplyginBlowup.Acoustic
