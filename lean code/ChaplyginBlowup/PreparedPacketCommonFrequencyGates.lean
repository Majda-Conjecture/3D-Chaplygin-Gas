import ChaplyginBlowup.SoundProfileClosedFlowCommonCost
import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphsCommonCost
import ChaplyginBlowup.OuterStageFrequencyBudget

/-! One explicit finite-order multiplier pays the state, residual, graph,
order exponent and prepared-flow gates at the same layer frequency. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology
namespace ChaplyginBlowup.Acoustic

/-- The maximum of the actual finite-order multipliers already used in
the state, residual, graph and lifted-flow estimates. -/
def preparedPacketCommonCostMultiplier (Cb : ℝ) (N : ℕ) : ℝ :=
  let L := soundFibreEquiv.symm.toContinuousLinearMap
  let Ls := (snd ℝ Space ℝ).comp L
  let Lv := (fst ℝ Space ℝ).comp L
  let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let Cstate := 20+5*(N:ℝ)+‖L‖
  let Cresidual := 67000+3*((N:ℝ)+1)+‖Ls‖+‖Lv‖
  let Cgraph := Cb*(1025+3*((N:ℝ)+1)+‖toCov‖)
  max 1 (max (11*Cstate) (max (4*Cresidual) (max Cgraph ((2:ℝ)^30*67))))

/-- Pay the five gates without identifying the separate coefficient
and derivative-order budgets. -/
theorem preparedPacket_commonCost_frequencyGates
    {Cb U UA freq : ℝ} (N : ℕ) (hU : 1 ≤ U) (hAU : UA ≤ U) (hf : 1 ≤ freq)
    (hPay : preparedPacketCommonCostMultiplier Cb N*U ≤ Real.log freq/4) :
    let L := soundFibreEquiv.symm.toContinuousLinearMap
    let Ls := (snd ℝ Space ℝ).comp L
    let Lv := (fst ℝ Space ℝ).comp L
    let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let Cstate := 20+5*(N:ℝ)+‖L‖
    let Cresidual := 67000+3*((N:ℝ)+1)+‖Ls‖+‖Lv‖
    4*Cstate*U ≤ Real.log freq ∧ 11*(Cstate*U) ≤ Real.log freq ∧
      4*Cresidual*U ≤ Real.log freq ∧
      Cb*((1025+3*((N:ℝ)+1)+‖toCov‖)*U) ≤ Real.log freq ∧
      (2:ℝ)^30*67*UA ≤ 1+Real.log freq := by
  intro L Ls Lv toCov Cstate Cresidual
  have costBound {c : ℝ} (hc : c ≤ preparedPacketCommonCostMultiplier Cb N) :
      c*U ≤ Real.log freq :=
    ((mul_le_mul_of_nonneg_right hc (zero_le_one.trans hU)).trans hPay).trans
      (by linarith only [Real.log_nonneg hf])
  have caps : 11*Cstate ≤ preparedPacketCommonCostMultiplier Cb N ∧
      4*Cresidual ≤ preparedPacketCommonCostMultiplier Cb N ∧
      Cb*(1025+3*((N:ℝ)+1)+‖toCov‖) ≤ preparedPacketCommonCostMultiplier Cb N ∧
      (2:ℝ)^30*67 ≤ preparedPacketCommonCostMultiplier Cb N := by
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have stateSmall : 4*Cstate ≤ 11*Cstate :=
    mul_le_mul_of_nonneg_right (by norm_num) (by dsimp only [Cstate]; positivity)
  exact ⟨costBound (stateSmall.trans caps.1),
    by simpa only [mul_assoc] using costBound caps.1,
    costBound caps.2.1,
    by simpa only [mul_assoc] using costBound caps.2.2.1,
    (mul_le_mul_of_nonneg_left hAU (by norm_num : (0:ℝ) ≤ 2^30*67)).trans
      ((costBound caps.2.2.2).trans (le_add_of_nonneg_left zero_le_one))⟩

/-- Include the actual finite-induction majorant and any remaining
finite-order costs in the manuscript's single order-selection function. -/
def preparedPacketScheduledProfileCost (Cmajor : ℝ) (degree : ℕ)
    (N : ℕ → ℕ) (Cb extra : ℕ → ℝ) (q : ℕ) : ℝ :=
  max (q:ℝ) (max (extra q) (preparedPacketCommonCostMultiplier (Cb q) (N q)*
    finiteSoundProfileLevelMajorant Cmajor (N q) degree (N q-2)))

/-- Use K's literal finite-induction cost in the actual maximal-order
schedule, paying the five gates simultaneously for the same frequency. -/
theorem exists_preparedPacket_scheduled_commonCost_payment
    (C η Cmajor : ℝ) (hη : 0 < η) (hMajor : 1 ≤ Cmajor) (q₀ degree : ℕ)
    (N : ℕ → ℕ) (Cb extra : ℕ → ℝ) :
    let Lcost := preparedPacketScheduledProfileCost Cmajor degree N Cb extra
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ z ≥ z₀,
      let q := outerManuscriptDerivativeOrder z q₀ Lcost
      Monotone q ∧ Tendsto q atTop atTop ∧ ∀ j,
        let n := N (q j)
        let factor := finiteSoundProfileLevelMajorant Cmajor n degree (n-2)
        let freq := outerLayerFrequency z j
        let Y := Real.exp ((outerFastScale z j)^(3/2:ℝ)/4)
        q₀ ≤ q j ∧ 1 ≤ Y ∧ Y^4 = freq ∧ 12/freq ≤ η ∧ 8/Y ≤ η ∧
        ∀ {Ξ ΞA : ℝ}, 1 ≤ ΞA → ΞA ≤ Ξ → Ξ ≤ C*outerFastScale z j →
          let U := factor*Ξ
          let UA := factor*ΞA
          let L := soundFibreEquiv.symm.toContinuousLinearMap
          let Ls := (snd ℝ Space ℝ).comp L
          let Lv := (fst ℝ Space ℝ).comp L
          let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
          let Cstate := 20+5*(n:ℝ)+‖L‖
          let Cresidual := 67000+3*((n:ℝ)+1)+‖Ls‖+‖Lv‖
          1 ≤ UA ∧ UA ≤ U ∧
            preparedPacketCommonCostMultiplier (Cb (q j)) n*U ≤ Real.log freq/4 ∧
            extra (q j)*Ξ ≤ Real.log freq/4 ∧
            4*Cstate*U ≤ Real.log freq ∧ 11*(Cstate*U) ≤ Real.log freq ∧
            4*Cresidual*U ≤ Real.log freq ∧
            Cb (q j)*((1025+3*((n:ℝ)+1)+‖toCov‖)*U) ≤ Real.log freq ∧
            (2:ℝ)^30*67*UA ≤ 1+Real.log freq := by
  intro Lcost
  obtain ⟨z₀,hz₀,budget⟩ := exists_outer_scheduled_profile_frequency_budget
    C η hη q₀ Lcost (fun q => le_max_left _ _)
  refine ⟨z₀,hz₀,fun z hz => ?_⟩
  intro q
  refine ⟨(budget z hz).1,(budget z hz).2.1,?_⟩
  intro j n factor freq Y
  obtain ⟨order,hY,scale,massGate,remainderGate,pay⟩ := (budget z hz).2.2 j
  refine ⟨order.1,hY,scale,massGate,remainderGate,?_⟩
  intro Ξ ΞA hΞA hAX hΞU U UA L Ls Lv toCov Cstate Cresidual
  have hFactor : 1 ≤ factor := one_le_finiteSoundProfileLevelMajorant hMajor n degree (n-2)
  have scales : 1 ≤ UA ∧ UA ≤ U :=
    ⟨one_le_mul_of_one_le_of_one_le hFactor hΞA,
      mul_le_mul_of_nonneg_left hAX (zero_le_one.trans hFactor)⟩
  have scalar : Lcost (q j)*Ξ ≤ Real.log freq/4 :=
    (pay (zero_le_one.trans (hΞA.trans hAX)) hΞU).1
  have common : preparedPacketCommonCostMultiplier (Cb (q j)) n*U ≤ Real.log freq/4 := calc
    _ = (preparedPacketCommonCostMultiplier (Cb (q j)) n*factor)*Ξ := by
      dsimp only [U]
      ring
    _ ≤ Lcost (q j)*Ξ := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans (hΞA.trans hAX))
    _ ≤ _ := scalar
  have hf : 1 ≤ freq := (show (1:ℝ) ≤ Y^4 from one_le_pow₀ hY).trans_eq scale
  exact ⟨scales.1,scales.2,common,
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (zero_le_one.trans (hΞA.trans hAX))).trans scalar,
    preparedPacket_commonCost_frequencyGates n (scales.1.trans scales.2) scales.2 hf common⟩

end ChaplyginBlowup.Acoustic
