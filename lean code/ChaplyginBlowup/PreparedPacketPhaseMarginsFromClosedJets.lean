import ChaplyginBlowup.ExactPacketPhaseGraphTimeWords
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCost

/-! The same closed phase supplies the spatial derivative cap used in the
physical momentum residual and the two graph jets used in the signed Hessian. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight

set_option maxHeartbeats 10000000 in
/-- Use the original transported phase and normal on the entire closed window.
The first and second spatial graph derivatives use the same finite cost. -/
theorem preparedPacket_phaseMargins_of_closedJets {T A r U : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hr : 1 ≤ r) (hU : 1 ≤ U) (hAU : A ≤ U) (hrU : r ≤ Real.exp U)
    {φ ψ : SpaceTime → ℝ} {normal : SpaceTime → Space} (B Hψ : ℕ → ℝ)
    (hB : ∀ j, 0 ≤ B j) (hHψ : ∀ j, 0 ≤ Hψ j) (hB₀ : B 0 ≤ Real.exp U) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let Dφ := 1+‖toCov‖*B 0
    let Dgraph := Dφ*weight 2 A r
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ψ S →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) (toCov (normal (t,x))) x) →
    EqOn (fun z => fderivWithin ℝ φ S z (1,0)) ψ S →
    ProfileTotalJetBound T normal 2 0 A r B → ProfileTotalJetBound T ψ 2 0 A r Hψ →
    (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ Dφ) ∧
    (1 ≤ Dφ ∧ Dφ ≤ Real.exp ((2+‖toCov‖)*U)) ∧
    (1 ≤ Dgraph ∧ Dgraph ≤ Real.exp ((8+(2:ℝ)^16+‖toCov‖)*U)) ∧
    ∀ (t : I) x i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ (t,y))) x‖ ≤ Dgraph^i := by
  intro I S toCov Dφ Dgraph hφ hn hψ hGrad hRate hNormal hTime
  have hDφ : 1 ≤ Dφ := by
    dsimp only [Dφ]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg toCov) (hB 0))
  have hEU : 1 ≤ Real.exp U := Real.one_le_exp (zero_le_one.trans hU)
  have hConst : 1+‖toCov‖ ≤ Real.exp ((1+‖toCov‖)*U) :=
    (le_mul_of_one_le_right (by positivity) hU).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hDexp : Dφ ≤ Real.exp ((2+‖toCov‖)*U) := calc
    _ ≤ (1+‖toCov‖)*Real.exp U :=
      (add_le_add hEU (mul_le_mul_of_nonneg_left hB₀ (norm_nonneg toCov))).trans_eq (by ring)
    _ ≤ Real.exp ((1+‖toCov‖)*U)*Real.exp U := mul_le_mul_of_nonneg_right hConst (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add,show (1+‖toCov‖)*U+U = (2+‖toCov‖)*U by ring]
  have hw : 1 ≤ weight 2 A r := by
    simpa [weight] using weight_mono_order hA hr (show 0 ≤ (2:ℕ) by decide)
  have hwExp : weight 2 A r ≤ Real.exp ((6+(2:ℝ)^16)*U) := by
    have hFact : (Nat.factorial 2:ℝ) = 2 := by norm_num [Nat.factorial]
    simpa only [hFact,Nat.cast_ofNat,show (2:ℝ)+2^2 = 6 by norm_num] using
      weight_le_exp_of_parameter_bounds hU hAU (zero_le_one.trans hr) hrU 2
  have hDgraph : 1 ≤ Dgraph := one_le_mul_of_one_le_of_one_le hDφ hw
  have hDgraphExp : Dgraph ≤ Real.exp ((8+(2:ℝ)^16+‖toCov‖)*U) := calc
    _ ≤ Real.exp ((2+‖toCov‖)*U)*Real.exp ((6+(2:ℝ)^16)*U) :=
      mul_le_mul hDexp hwExp (zero_le_one.trans hw) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add, show (2+‖toCov‖)*U+(6+(2:ℝ)^16)*U = (8+(2:ℝ)^16+‖toCov‖)*U by ring]
  refine ⟨?_,⟨hDφ,hDexp⟩,⟨hDgraph,hDgraphExp⟩,?_⟩
  · intro t x
    have hn₀ : ‖normal (t,x)‖ ≤ B 0 := by
      simpa [profileSlabTimeSlice,iteratedDerivWithin_zero,norm_iteratedFDeriv_zero,weight] using
        hNormal t 0 (by decide) x 0
    rw [(hGrad t x).fderiv]
    exact ((toCov.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn₀ (norm_nonneg toCov))).trans
      (le_add_of_nonneg_left zero_le_one)
  · intro t x i hi h₂
    have graphWords := (closedPacketPhaseGraph_words_of_closed_phase hT hA hr φ ψ normal B Hψ hB hHψ
      hφ hn hψ hGrad hRate hNormal hTime).1
    exact ((graphWords t i (zero_lt_one.trans_le hi) x).trans
      (mul_le_mul_of_nonneg_left (weight_mono_order hA hr h₂) (zero_le_one.trans hDφ))).trans
      (le_self_pow₀ hDgraph (Nat.ne_of_gt (zero_lt_one.trans_le hi)))

end ChaplyginBlowup.Acoustic
