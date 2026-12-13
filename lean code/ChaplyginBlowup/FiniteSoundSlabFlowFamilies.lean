import ChaplyginBlowup.ClosedSlabFlowSpatialFamilies
import ChaplyginBlowup.PhysicalFlowGradientFiniteTime
import ChaplyginBlowup.LagrangianFlowBounds

/-! Build both spatial multiplier families from the same initialized
particle flow and the physical background tensors used in the right inverse. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 10000000 in
/-- The flow and mass multipliers use the actual first variation, the
material derivative of `Dv`, and the actual mass residual on the closed slab. -/
theorem finiteSoundSlab_has_flow_and_mass_families {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U) (hc : ContDiffOn ℝ 2 c U)
    (hPos : ∀ z ∈ U, 0 < c z) (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O) (hIni : ∀ x, X (0,x) = x) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let e := momentumResidual ρ v
    S ⊆ O → S ⊆ U →
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => velocityJacobian e (t,x))) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => γ (t,x)) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => velocityJacobian e (t,x)) →
    HasContinuousBoundedSpatialDerivativesTo 2 (fun (t : I) x => v (t,x)) →
    HasContinuousBoundedSpatialDerivativesTo 3 (fun (t : I) x => c (t,x)) →
    ∀ {M : ℝ≥0} {K L d : ℝ}, 0 ≤ K → 0 ≤ L → 0 < d →
    (∀ (t : I) x, ‖v (t,x)‖ ≤ M) →
    (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K) →
    (∀ (t : I) x, ‖inverseFlowJacobian X (t,x)‖ ≤ K) →
    (∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ (t : I) x, d ≤ lagrangianMass X ρ (t,x)) →
    Nonempty (FlowSpatialFamily T X v) ∧ Nonempty (MassSpatialFamily T X v ρ) := by
  intro I S ρ γ e hSO hSU hXs hvs hcs hγs hes hγWord hE hV hC M K L d hK hL hd hvM hFwd hInv hGrad hMass
  have hρ : ContDiffOn ℝ 2 ρ U := hc.inv (fun z hz => (hPos z hz).ne')
  have hρd (t : I) (x : Space) : HasFDerivWithinAt ρ (fderiv ℝ ρ (t,x)) S (t,x) :=
    ((hρ.contDiffAt (hU.mem_nhds (hSU ⟨t.property,mem_univ _⟩))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hρpos (t : I) (x : Space) : 0 < ρ (t,x) := inv_pos.mpr (hPos _ (hSU ⟨t.property,mem_univ _⟩))
  have hPath (t : I) (x : Space) : HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t := by
    have hz : ((t:ℝ),x) ∈ O := hSO ⟨t.property,mem_univ _⟩
    have h := hasDerivAt_timeSlice ((hX.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num))
    have hEq := hFlow hz
    change directional (1,0) X (t,x) = v (t,X (t,x)) at hEq
    rw [← hEq]
    exact h.hasDerivWithinAt
  have hJac (t : I) (x : Space) := (flowJacobian_hasDerivAt_of_contDiffTwo hO hU hX hv hMap hFlow
    (hSO ⟨t.property,mem_univ x⟩)).hasDerivWithinAt (s := I)
  have hGradD (t : I) (x : Space) : HasFDerivWithinAt (velocityJacobian v)
      (fderiv ℝ (velocityJacobian v) (t,x)) S (t,x) :=
    (((velocityJacobian_contDiffOn_one_of_two hU hv).contDiffAt
      (hU.mem_nhds (hSU ⟨t.property,mem_univ x⟩))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hUnit (t : I) (x : Space) : IsUnit (velocityJacobian X (t,x)) := by
    apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    rw [LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    have hj := flowDeterminant_pos_of_contDiffTwo hO hU hX hv hMap hFlow hIni
      (fun s hs => hSO ⟨hs,mem_univ x⟩) t.property
    rw [Piola.jacobian_eq_matrix ((hXs t).differentiable (by simp) x),LinearMap.det_toMatrix] at hj
    exact hj.ne'
  obtain ⟨hDx,hD⟩ := materialVelocityJacobian_firstWords_of_finiteTimeResidual hU hSU hc hv hcs hvs hes hC hV hE
  exact ⟨exists_flowSpatialFamily_of_closedPaths hT.le hXs hvs hPath hJac hGradD hUnit hvM hK hL hFwd hInv hGrad hDx hD,
    exists_massSpatialFamily_of_closedPaths hT.le hXs (fun t => (hvs t).differentiable (by simp)) hPath hJac
      hρd hρpos hd hMass hvM hγs hγWord⟩

end ChaplyginBlowup.Acoustic
