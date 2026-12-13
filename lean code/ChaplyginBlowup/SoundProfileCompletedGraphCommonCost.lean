import ChaplyginBlowup.PreparedPacketGraphExponent
import ChaplyginBlowup.SoundProfileClosedCostInduction
import ChaplyginBlowup.SoundProfileTerminalResidualExponentialCost

/-! The completed finite profiles determine a frequency gate before
their phase is evaluated. The order exponent uses only `UA`. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13000000 in
theorem ClosedSoundProfilePrefix.phaseGraphCost_le_of_commonCost (b : ℕ) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧
    ∀ {T a R Peak U UA : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
      {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading),
      1 ≤ UA → UA ≤ U → 0 ≤ Peak → Peak ≤ Real.exp U → P.CommonCostBound U UA →
      ∀ C B Hparent Hψ : ℕ → ℝ,
      (∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U)) →
      (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) →
      (∀ j ≤ 2, 0 ≤ Hψ j ∧ Hψ j ≤ Real.exp U) →
      let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
      let D := 1+‖toCov‖*B 0
      let Ctime := ∑ j ∈ range 3, Hψ j
      let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
      let Sc (j : ℕ) := Hparent j+∑ i ∈ Icc 1 N, wt i j
      let Rc (j : ℕ) := ∑ k ∈ Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
      let HC := (∑ j ∈ range 4, Sc j)+(∑ j ∈ range 3, |Rc j|)
      let L := preparedPacketPhaseGraphOrderCap P.A (2*P.r) Ctime HC P.r D b
      let A₀ := max P.A 33
      let Ader := (2:ℝ)^15*((2:ℝ)^15*(A₀+(1+A₀)))
      let U₁ := (1025+3*((N:ℝ)+1)+‖toCov‖)*U
      L ≤ Real.exp (Cb*U₁) ∧ Ader ≤ (2:ℝ)^30*67*UA := by
  obtain ⟨Cb,hCb,hGraph⟩ := preparedPacketPhaseGraph_orderCap_le_exp b
  refine ⟨Cb,hCb,?_⟩
  intro T a R Peak U UA N X normal K old φ amp leading P hUA hAU hPeak hPU hCost C B Hparent Hψ hCB hPar hψ
    toCov D Ctime wt Sc Rc HC L A₀ Ader U₁
  have hU := hUA.trans hAU
  have hU₀ := zero_le_one.trans hU
  have hA : P.A ≤ UA := by linarith only [hCost.1]
  have hR₀ := zero_le_one.trans P.radius_one_le
  have hCov : 0 ≤ ‖toCov‖ := norm_nonneg toCov
  let Nc : ℝ := 1025+3*((N:ℝ)+1)+‖toCov‖
  have hN₀ : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have pad {d : ℝ} (hd : d ≤ Nc) : Real.exp (d*U) ≤ Real.exp U₁ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hU₀)
  have h1 : (1:ℝ) ≤ Nc := by dsimp only [Nc]; linarith only [hN₀,hCov]
  have hUU₁ : U ≤ U₁ := le_mul_of_one_le_left hU₀ h1
  have hHψ (j : ℕ) (hj : j ∈ range 3) : 0 ≤ Hψ j ∧ Hψ j ≤ Real.exp U := by
    apply hψ j
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  have hCtime : 0 ≤ Ctime := sum_nonneg fun j hj => (hHψ j hj).1
  have hTexp : Ctime ≤ Real.exp U₁ := by
    have hSum : Ctime ≤ 3*Real.exp U := by
      calc
        _ ≤ ∑ _j ∈ range 3, Real.exp U := sum_le_sum fun j hj => (hHψ j hj).2
        _ = _ := by simp
    have hThree : (3:ℝ) ≤ Real.exp (2*U) := by linarith only [Real.add_one_le_exp (2*U),hU]
    refine hSum.trans ((mul_le_mul_of_nonneg_right hThree (Real.exp_nonneg U)).trans ?_)
    rw [← Real.exp_add,show 2*U+U = 3*U by ring]
    apply pad
    dsimp only [Nc]
    linarith only [hN₀,hCov]
  have hB := (hCB 0 (by decide)).2
  have hD : 0 ≤ D := by dsimp only [D]; positivity [hB.1]
  have hDexp : D ≤ Real.exp U₁ := by
    have hEU : 1 ≤ Real.exp U := Real.one_le_exp hU₀
    have hMul : ‖toCov‖*B 0 ≤ ‖toCov‖*Real.exp U := mul_le_mul_of_nonneg_left hB.2 hCov
    have hc : 1+‖toCov‖ ≤ Real.exp ((1+‖toCov‖)*U) := by
      have h := le_mul_of_one_le_right (show 0 ≤ 1+‖toCov‖ by positivity) hU
      linarith only [Real.add_one_le_exp ((1+‖toCov‖)*U),h]
    calc
      _ ≤ (1+‖toCov‖)*Real.exp U := (add_le_add hEU hMul).trans_eq (by ring)
      _ ≤ Real.exp ((1+‖toCov‖)*U)*Real.exp U := mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
      _ = Real.exp ((2+‖toCov‖)*U) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := pad (by dsimp only [Nc]; linarith only [hN₀])
  have hRexp : 2*P.r ≤ Real.exp U₁ := by
    have hTwo : (2:ℝ) ≤ Real.exp U := by linarith only [hU,Real.add_one_le_exp U]
    refine (mul_le_mul hTwo hCost.2.1 hR₀ (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add,← two_mul]
    exact pad (by dsimp only [Nc]; linarith only [hN₀,hCov])
  obtain ⟨hHC,hHCexp⟩ : 0 ≤ HC ∧ HC ≤ Real.exp ((1020+3*((N:ℝ)+1))*U) :=
    P.stateAndResidualCost_le_exp hU hPeak hPU C B Hparent hCB hPar
      (fun i hi j _ => hCost.2.2 i (mem_Icc.mp hi).2 j)
  have hHC' := hHCexp.trans (pad (by dsimp only [Nc]; linarith only [hCov]))
  have hPexp := hCost.2.1.trans (Real.exp_le_exp.mpr hUU₁)
  refine ⟨hGraph (hU.trans hUU₁) (hA.trans (hAU.trans hUU₁)) (by positivity) hCtime hHC hR₀ hD
    hRexp hTexp hHC' hPexp hDexp,preparedPacketPhaseGraph_derivativeExponent_le hUA hA⟩

end ChaplyginBlowup.Acoustic
