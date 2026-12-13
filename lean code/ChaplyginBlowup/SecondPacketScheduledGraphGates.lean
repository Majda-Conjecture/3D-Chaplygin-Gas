import ChaplyginBlowup.SecondPacketScheduledHistoryCost
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCost
import ChaplyginBlowup.SoundProfileCompletedGraphCommonCost
import ChaplyginBlowup.PreparedPacketCommonFrequencyGates

/-! The very same completed prefix pays the order graph and normalized
physical residual caps at the prescribed second-layer frequency. -/

noncomputable section
open Set Finset Filter ContinuousLinearMap InnerProductSpace
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 15500 in
set_option maxHeartbeats 25000000 in
theorem eventually_second_packet_graph_gates_from_common_cost
    (b N : ℕ) (E : ℝ) (hE : 0 ≤ E) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {T a R Peak U UA H : ℝ} {X normal : SpaceTime → Space} {K : Set Space}
      {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile},
    ∀ (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading),
    1 ≤ UA → UA ≤ U → U ≤ E*z^2 → 0 ≤ Peak → Peak ≤ Real.exp U →
    P.CommonCostBound U UA → 0 ≤ H → H ≤ Real.exp U →
    let f := outerLayerFrequency z 1
    let G := 1+Real.log f
    let Y := Real.exp (Real.log f/4)
    let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let Dφ := 1+‖toCov‖*H
    let Ctime := ∑ _j ∈ Finset.range 3, H
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := H+∑ i ∈ Finset.Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N),
      closedProfileResidualCoefficientCost N k j (fun _ => H) (fun _ => H) wt wt
    let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
    let L := preparedPacketPhaseGraphOrderCap P.A (2*P.r) Ctime HC P.r Dφ b
    let A₀ := max P.A 33
    let Ader := (2:ℝ)^15*((2:ℝ)^15*(A₀+(1+A₀)))
    let Ls := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Lv := (fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Cmass := ‖Ls‖*(HC*weight 1 P.A P.r)
    let Cmom := ‖Lv‖*(4*(HC*weight 2 P.A P.r))
    1 ≤ f ∧ 1 ≤ G ∧ 1 ≤ Y ∧ Y^4 = f ∧ L ≤ f ∧ Ader ≤ G ∧
      Dφ ≤ Y ∧ 0 ≤ Cmass ∧ Cmass ≤ Y ∧ 0 ≤ Cmom ∧ Cmom ≤ Y := by
  obtain ⟨Cb,_hCb,graph⟩ := ClosedSoundProfilePrefix.phaseGraphCost_le_of_commonCost b
  let cov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let M := preparedPacketCommonCostMultiplier Cb N
  let D := 4*M+4*(2+‖cov‖)
  have hM : 0 ≤ M := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (max 3 (D*E))] with z hz
  intro T a R Peak U UA H X normal K old φ amp leading P hUA hAU hU hPeak peakPrice common hH capH
    f G Y toCov Dφ Ctime wt Sc Rc HC L A₀ Ader Ls' Lv' Cmass Cmom
  have z0 : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 3).trans ((le_max_left _ _).trans hz)
  have f1 : 1 ≤ f := Real.one_le_exp (Real.rpow_nonneg (sq_nonneg _) _)
  have logF : Real.log f = z^3 := log_second_packet_frequency_eq z0
  have U₁ : 1 ≤ U := hUA.trans hAU
  have U₀ := zero_le_one.trans U₁
  have budget (x : ℝ) (hx : 0 ≤ x) (hD : x ≤ D) : x*U ≤ Real.log f := by
    rw [logF]
    calc
      _ ≤ x*(E*z^2) := mul_le_mul_of_nonneg_left hU hx
      _ = (x*E)*z^2 := by ring
      _ ≤ (D*E)*z^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hE) (sq_nonneg _)
      _ ≤ z*z^2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hz) (sq_nonneg _)
      _ = _ := by ring
  have basic : M*U ≤ Real.log f/4 := by
    have h := budget (4*M) (mul_nonneg (by norm_num) hM)
      (by unfold D; linarith only [norm_nonneg cov])
    linarith only [h]
  have dGate : 4*(2+‖cov‖)*U ≤ Real.log f := budget _ (by positivity)
    (by unfold D; linarith only [hM])
  obtain ⟨_,_,rGate,gGate,aGate⟩ :=
    preparedPacket_commonCost_frequencyGates N U₁ hAU f1 basic
  obtain ⟨Lg,Ag⟩ := graph P hUA hAU hPeak peakPrice common (fun _ => H) (fun _ => H)
    (fun _ => H) (fun _ => H) (fun _ _ => ⟨⟨hH,capH⟩,hH,capH⟩)
    (fun _ _ => ⟨hH,capH⟩) (fun _ _ => ⟨hH,capH⟩)
  obtain ⟨m₀,p₀,_,_,cost⟩ := P.newtonResidualCaps_le_exp_of_commonCost U₁ hPeak peakPrice common hAU
    (fun _ => H) (fun _ => H) (fun _ => H) (fun _ _ => ⟨⟨hH,capH⟩,hH,capH⟩)
    (fun _ _ => ⟨hH,capH⟩)
  obtain ⟨Y₁,Ypow,mp,pp⟩ := cost f1 rGate
  have Le : L ≤ f := Lg.trans
    ((Real.exp_le_exp.mpr gGate).trans_eq (Real.exp_log (zero_lt_one.trans_le f1)))
  have Ae : Ader ≤ G := Ag.trans aGate
  have dBound : Dφ ≤ Real.exp ((2+‖cov‖)*U) := calc
    _ ≤ (1+‖cov‖)*Real.exp U := (add_le_add (Real.one_le_exp U₀)
      (mul_le_mul_of_nonneg_left capH (norm_nonneg cov))).trans_eq (by ring)
    _ ≤ Real.exp ((1+‖cov‖)*U)*Real.exp U := by
      have h := le_mul_of_one_le_right (show 0 ≤ 1+‖cov‖ by positivity) U₁
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp ((1+‖cov‖)*U),h]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; ring_nf
  exact ⟨f1,le_add_of_nonneg_right (Real.log_nonneg f1),Y₁,Ypow,Le,Ae,
    dBound.trans (Real.exp_le_exp.mpr (by linarith only [dGate])),m₀,mp,p₀,pp⟩

end ChaplyginBlowup.Seed
