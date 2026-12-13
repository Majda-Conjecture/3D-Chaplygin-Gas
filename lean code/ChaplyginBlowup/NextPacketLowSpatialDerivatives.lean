import ChaplyginBlowup.WeightedLowSpatialJetBound
import ChaplyginBlowup.OuterExactParentClassOnNextWindow

/-! One measured cost controls the same actual parent state, forward
deformation and inverse deformation through the fixed low spatial orders. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem NextPacketParentDerivativeClass.low_spatial_derivatives
    {T R y C : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (data : NextPacketParentDerivativeClass T R y C f Φ) :
    let J := 36*Real.exp ((3:ℝ)^16*(C*y^(7/16:ℝ)))
    let X (w : SpaceTime) := Φ w.1 w.2
    ∀ (t : Icc (0:ℝ) T) (m : ℕ), m ≤ 3 → ∀ x : Space,
      ‖iteratedFDeriv ℝ m (fun p => flowSoundField f (t,p)) x‖ ≤ J ∧
      ‖iteratedFDeriv ℝ m (fun a => velocityJacobian X (t,a)-1) x‖ ≤ J ∧
      ‖iteratedFDeriv ℝ m (fun a => inverseFlowJacobian X (t,a)-1) x‖ ≤ J := by
  intro J X t m hm x
  obtain ⟨H,r,A,hH,hr,hA,cost,flow,state⟩ := data
  have physical := (state t 0 (by decide)).low_spatial_jet_le_exp_of_log_cost hH hr hA cost m hm x
  have measured := flow (0:Fin 3) t
  have jac := measured.2.2.1.low_spatial_jet_le_exp_of_log_cost hH hr hA cost m hm x
  have invJac := measured.2.2.2.low_spatial_jet_le_exp_of_log_cost hH hr hA cost m hm x
  exact ⟨by simpa only [iteratedDerivWithin_zero] using physical,
    by simpa only [Fin.val_zero,iteratedDerivWithin_zero] using jac,
    by simpa only [Fin.val_zero,iteratedDerivWithin_zero] using invJac⟩

end ChaplyginBlowup.Seed
