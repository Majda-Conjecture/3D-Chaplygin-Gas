import ChaplyginBlowup.SoundProfileCompletedGraphCommonCost

/-! Pay both measured phase-graph gates using the finite profile cost
before evaluating the new frequency. -/

noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 8000000 in
/-- The graph and its derivative exponent use the same completed prefix.
The threshold coefficient depends on the cutoff, the fixed base order
and the constants in the finite profile induction. -/
theorem exists_preparedPacket_graphGates_of_finiteMajorant
    {Cmajor : ℝ} (hCmajor : 1 ≤ Cmajor) (b N degree : ℕ) :
    ∃ Lgraph : ℝ, 1 ≤ Lgraph ∧
    ∀ {T a R Peak Ξ ΞA freq : ℝ} {X normal : SpaceTime → Space} {K : Set Space}
      {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      {leading : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading),
      let major := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
      let U := major*Ξ
      let UA := major*ΞA
      1 ≤ ΞA → ΞA ≤ Ξ → 1 ≤ freq → Lgraph*Ξ ≤ Real.log freq →
      0 ≤ Peak → Peak ≤ Real.exp U → P.CommonCostBound U UA →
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
      L ≤ freq ∧ Ader ≤ 1+Real.log freq := by
  obtain ⟨Cb,hCb,graph⟩ := ClosedSoundProfilePrefix.phaseGraphCost_le_of_commonCost b
  let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let k := 1025+3*((N:ℝ)+1)+‖toCov‖
  let d := (2:ℝ)^30*67
  let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
  let B := max 1 (max (Cb*k) d)
  have hM : 1 ≤ M := one_le_finiteSoundProfileLevelMajorant hCmajor N degree (N-2)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B*M, one_le_mul_of_one_le_of_one_le hB hM, ?_⟩
  intro T a R Peak Ξ ΞA freq X normal K old φ amp leading P major U UA
    hΞA hAU hf hLog hPeak hPeakU hCost C Cnormal Hparent Hψ hWords hParent hψ
    cov D Ctime wt Sc Rc HC L A₀ Ader
  have hΞ₀ : 0 ≤ Ξ := zero_le_one.trans (hΞA.trans hAU)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hUA : 1 ≤ UA := one_le_mul_of_one_le_of_one_le hM hΞA
  have hUU : UA ≤ U := mul_le_mul_of_nonneg_left hAU hM₀
  obtain ⟨hL,hA⟩ := @graph T a R Peak U UA N X normal K old φ amp leading P
    hUA hUU hPeak hPeakU hCost C Cnormal Hparent Hψ hWords hParent hψ
  have hU₀ : 0 ≤ U := mul_nonneg hM₀ hΞ₀
  have hPay : B*U ≤ Real.log freq := by simpa only [U,major,M,mul_assoc] using hLog
  have hkB : Cb*k ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hdB : d ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hSmall : Cb*(k*U) ≤ Real.log freq := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hkB hU₀).trans hPay
  have hAder : d*UA ≤ Real.log freq :=
    (mul_le_mul_of_nonneg_left hUU (by unfold d; positivity)).trans
      ((mul_le_mul_of_nonneg_right hdB hU₀).trans hPay)
  refine ⟨hL.trans ((Real.exp_le_exp.mpr hSmall).trans_eq (Real.exp_log (zero_lt_one.trans_le hf))),?_⟩
  exact hA.trans (hAder.trans (le_add_of_nonneg_left zero_le_one))

end ChaplyginBlowup.Acoustic
