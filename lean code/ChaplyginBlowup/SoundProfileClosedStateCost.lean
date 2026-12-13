import ChaplyginBlowup.SoundProfileClosedNewtonResidualCost
import ChaplyginBlowup.SoundProfileClosedStateMargins

/-! The actual completed word sum pays the state-distance and lifted-flow
coefficients before the new frequency is selected. -/

noncomputable section
open Set Finset
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

/-- The same common prefix cost controls its value cap, the finite state
sum and the first-jet coefficient used in the actual lifted flow. -/
theorem ClosedSoundProfilePrefix.stateCaps_le_exp_of_commonCost
    {T a R Peak U UA : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hU : 1 ≤ U) (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) (hAU : UA ≤ U) :
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let L := soundFibreEquiv.symm.toContinuousLinearMap
    let Bstate := ‖L‖*Bword*weight 1 P.A P.r
    let Cstate := 20+5*(N:ℝ)+‖L‖
    0 ≤ Bstate ∧ Bstate ≤ Real.exp (Cstate*U) ∧
      (N:ℝ)*Bstate ≤ Real.exp (Cstate*U) ∧
      5*Bstate ≤ Real.exp (Cstate*U) ∧
      ∀ {freq : ℝ}, 1 ≤ freq → 4*Cstate*U ≤ Real.log freq →
        let Y := Real.exp (Real.log freq/4)
        1 ≤ Y ∧ Y^4 = freq ∧ Bstate ≤ Y ∧ (N:ℝ)*Bstate ≤ Y ∧ 5*Bstate ≤ Y := by
  intro Bword L Bstate Cstate
  have hTwo : 2 ≤ Real.exp U := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have term (i : ℕ) (hi : i ∈ Finset.Icc 1 N) (j : ℕ) :
      P.meanCap i j+Peak*P.oscillationCap i j ≤ Real.exp (3*U) := calc
    _ ≤ Real.exp U+Real.exp U*Real.exp U :=
      add_le_add (hCost.2.2 i (Finset.mem_Icc.mp hi).2 j).1
        (mul_le_mul hPeakU (hCost.2.2 i (Finset.mem_Icc.mp hi).2 j).2
          (P.caps_nonneg i j).2 (Real.exp_nonneg _))
    _ ≤ Real.exp U*Real.exp U+Real.exp U*Real.exp U :=
      add_le_add (le_mul_of_one_le_right (Real.exp_nonneg _)
        (Real.one_le_exp (zero_le_one.trans hU))) le_rfl
    _ = 2*(Real.exp U*Real.exp U) := by ring
    _ ≤ Real.exp U*(Real.exp U*Real.exp U) :=
      mul_le_mul_of_nonneg_right hTwo (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have wordBound : Bword ≤ (1+4*(N:ℝ))*Real.exp (3*U) := calc
    _ ≤ Real.exp (3*U)+∑ i ∈ Finset.Icc 1 N, ∑ _j ∈ range 4, Real.exp (3*U) :=
      add_le_add (Real.one_le_exp (mul_nonneg (by norm_num) (zero_le_one.trans hU)))
        (sum_le_sum fun i hi => sum_le_sum fun j _ => term i hi j)
    _ = _ := by
      simp only [sum_const,card_range,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_ofNat]
      ring
  have constantCap {c : ℝ} (hc : 0 ≤ c) : c ≤ Real.exp (c*U) :=
    (le_mul_of_one_le_right hc hU).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have wordCap : Bword ≤ Real.exp ((4+4*(N:ℝ))*U) := wordBound.trans (calc
    _ ≤ Real.exp ((1+4*(N:ℝ))*U)*Real.exp (3*U) :=
      mul_le_mul_of_nonneg_right (constantCap (by positivity)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring)
  have nonneg : 0 ≤ Bword ∧ 0 ≤ weight 1 P.A P.r := by
    refine ⟨add_nonneg zero_le_one (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      add_nonneg (P.caps_nonneg i j).1 (mul_nonneg hPeak (P.caps_nonneg i j).2)),?_⟩
    have hr := zero_le_one.trans P.radius_one_le
    dsimp only [weight]
    positivity
  have weightCap : weight 1 P.A P.r ≤ Real.exp (3*U) := by
    convert weight_le_exp_of_parameter_bounds hU
      ((le_add_of_nonneg_left zero_le_one).trans (hCost.1.trans hAU))
      (zero_le_one.trans P.radius_one_le) hCost.2.1 1 using 1
    norm_num
  have baseCap : Bstate ≤ Real.exp ((7+4*(N:ℝ)+‖L‖)*U) := calc
    _ ≤ Real.exp (‖L‖*U)*Real.exp ((4+4*(N:ℝ))*U)*Real.exp (3*U) :=
      mul_le_mul (mul_le_mul (constantCap (norm_nonneg _)) wordCap nonneg.1 (Real.exp_nonneg _))
        weightCap nonneg.2 (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have scaledCap {c : ℝ} (hc : 0 ≤ c) :
      c*Bstate ≤ Real.exp ((c+7+4*(N:ℝ)+‖L‖)*U) := calc
    _ ≤ Real.exp (c*U)*Real.exp ((7+4*(N:ℝ)+‖L‖)*U) :=
      mul_le_mul (constantCap hc) baseCap
        (mul_nonneg (mul_nonneg (norm_nonneg _) nonneg.1) nonneg.2) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have relax {c : ℝ} (hc : c ≤ Cstate) : Real.exp (c*U) ≤ Real.exp (Cstate*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hU))
  refine ⟨mul_nonneg (mul_nonneg (norm_nonneg _) nonneg.1) nonneg.2,
    baseCap.trans (relax (by dsimp only [Cstate]; linarith only [Nat.cast_nonneg (α := ℝ) N])),
    (scaledCap (Nat.cast_nonneg N)).trans (relax (by dsimp only [Cstate]; ring_nf; norm_num)),
    (scaledCap (by norm_num : (0 : ℝ) ≤ 5)).trans
      (relax (by dsimp only [Cstate]; linarith only [Nat.cast_nonneg (α := ℝ) N])), ?_⟩
  intro freq hf hPay Y
  have paid : Real.exp (Cstate*U) ≤ Y := Real.exp_le_exp.mpr (by linarith only [hPay])
  exact ⟨Real.one_le_exp (div_nonneg (Real.log_nonneg hf) (by norm_num)),
    ((Real.exp_nat_mul (Real.log freq/4) 4).symm.trans
      (congrArg Real.exp (show (4:ℝ)*(Real.log freq/4) = Real.log freq by ring))).trans
      (Real.exp_log (zero_lt_one.trans_le hf)),
    (baseCap.trans (relax (by dsimp only [Cstate]; linarith only [Nat.cast_nonneg (α := ℝ) N]))).trans paid,
    ((scaledCap (Nat.cast_nonneg N)).trans
      (relax (by dsimp only [Cstate]; ring_nf; norm_num))).trans paid,
    ((scaledCap (by norm_num : (0:ℝ) ≤ 5)).trans
      (relax (by dsimp only [Cstate]; linarith only [Nat.cast_nonneg (α := ℝ) N]))).trans paid⟩

/-- The common cost of the same actual prefix pays its state margin;
the sound perturbation still starts at inverse frequency squared. -/
theorem ClosedSoundProfilePrefix.closedPhaseGraph_stateMargins_of_commonCost
    {T w R Peak freq U UA d D ν e : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (hν : 0 ≤ ν) (he : 0 < e)
    (hU : 1 ≤ U) (hPeakU : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) (hAU : UA ≤ U) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bstate := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Z (z : SpaceTime) := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let Cstate := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
    4*Cstate*U ≤ Real.log freq → e⁻¹ ≤ Real.exp (Real.log freq/4) →
    (∀ z ∈ S, d+2*e ≤ c z ∧ c z ≤ D-2*e ∧ ‖v z‖+2*(1+ν)*e ≤ ν*c z) →
    ∀ z ∈ S, d+e ≤ (Z z).snd ∧ (Z z).snd ≤ D-e ∧
      ‖(Z z).fst‖+(1+ν)*e ≤ ν*(Z z).snd ∧
      |(Z z).snd-c z| ≤ (((Finset.Icc 2 N).card:ℝ)*Bstate)*(freq^2)⁻¹ := by
  intro I S Bword Bstate V Z Cstate hPay hE hParent
  have paid := (P.stateCaps_le_exp_of_commonCost hU hPeak hPeakU hCost hAU).2.2.2.2 hf hPay
  exact P.closedPhaseGraph_stateMargins_of_quarter_frequency hN hT hf hPeak hAmp hν he
    paid.1 paid.2.1 paid.2.2.2.1 hE hParent

end ChaplyginBlowup.Acoustic
