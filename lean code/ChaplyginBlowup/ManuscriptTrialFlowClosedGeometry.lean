import ChaplyginBlowup.ManuscriptExactTrialFlowAgreement
import ChaplyginBlowup.ClosedSlabActualFlowGeometry
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema
import ChaplyginBlowup.ParticleFlowContDiffTwo

/-! The classical closed particle geometry keeps the same physical flow
and quantitative Jacobian parameter as the Newton correction trial. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13500000 in
theorem ManuscriptNewtonTrialLowGeometry.exists_same_closed_flow_geometry
    {T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R : ℝ} {bLin : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {Bg : List Space → Trace T EnergySpace}
    (hT : 0 < T) (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      EqOn X g.X S ∧ EqOn Y g.Y S ∧ (∀ x, X (0,x) = x) ∧
      ClosedSlabFlowRegularity T X v ∧ ContDiffOn ℝ 2 X S ∧ ContDiffOn ℝ 1 Y S ∧
      (∀ z ∈ S, ‖velocityJacobian X z‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X z‖ ≤ g.flow_bound) ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
      (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2) S) ∧
      (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2) S) := by
  intro I S
  obtain ⟨Φ,hX,hY,hX₂,hFaces,hKF,hKG⟩ := g.exists_same_closed_flow_homeomorphisms hT hv Pv
  let X (z : SpaceTime) := Φ z.1 z.2
  let Y (z : SpaceTime) := (Φ z.1).symm z.2
  let K : ℝ≥0 := ⟨g.flow_bound,zero_le_one.trans g.flow_bound_lower⟩
  have hx (x : Space) : X (0,x) = x := (hX ⟨⟨le_rfl,hT.le⟩,mem_univ x⟩).trans (g.flow_initial x)
  have hOde (t : I) (x : Space) : HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t := by
    have he (s : ℝ) (hs : s ∈ I) : X (s,x) = g.X (s,x) := hX ⟨hs,mem_univ x⟩
    rw [he t t.property]
    exact (g.flow_rate t x).congr_of_mem he t.property
  have hData := Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ _)
  obtain ⟨A,hA⟩ := exists_smoothTimeField_of_spatial_trace (fun (t : I) x => v (t,x)) hData.1 hData.2.2.2.1
  let L := ‖A.derivative.field‖₊
  have hGrad (t : I) (x : Space) : ‖velocityJacobian v (t,x)‖ ≤ L := by
    change ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ ‖A.derivative.field‖
    rw [show (fun y => v (t,y)) = A.field t from (funext (hA t)).symm,← A.derivativeField_eq]
    exact ((A.derivative.field t).norm_coe_le_norm x).trans (A.derivative.field.norm_coe_le_norm t)
  have hBounds := flowJacobian_bounds_of_forward_inverse_essSup K.coe_nonneg Φ
    (fun t => (hFaces t).1) (fun t => (hFaces t).2) hKF hKG
  have hAnti (t : I) : AntilipschitzWith K (Φ t : Space → Space) := by
    have hLip : LipschitzWith K ((Φ t).symm : Space → Space) := by
      refine lipschitzWith_of_nnnorm_fderiv_le ((hFaces t).2.differentiable (by simp)) fun x => ?_
      apply NNReal.coe_le_coe.mp
      have hInv := inverseFlowJacobian_eq_fderiv_symm Φ t ((Φ t).symm x)
        ((hFaces t).1.differentiable (by simp)) ((hFaces t).2.differentiable (by simp))
      rw [(Φ t).apply_symm_apply] at hInv
      change ‖fderiv ℝ ((Φ t).symm : Space → Space) x‖ ≤ (K:ℝ)
      rw [← hInv]
      exact (hBounds (t,(Φ t).symm x) ⟨t.property,mem_univ _⟩).2
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro x y
    simpa only [Homeomorph.symm_apply_apply] using hLip.dist_le_mul (Φ t x) (Φ t y)
  have hDet (t : I) (x : Space) : (Piola.jacobian (fun y => X (t,y)) x).det ≠ 0 := by
    have hDiff := (hFaces t).1.differentiable (by simp) x
    have hUnit := (jacobian_isUnit_of_antilipschitz hDiff (hAnti t)).1
    rw [Piola.jacobian_eq_matrix hDiff,LinearMap.det_toMatrix,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det]
    exact ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hUnit
  obtain ⟨_,_,_,_,_,_,hReg,_,hY₁,_,_,hXjets,hYjets⟩ := exists_closedSlabActualFlowGeometry hT Φ v L K
    hx hOde hv.continuous.continuousOn hData.1 hData.2.2.2.1 hGrad hDet
    (fun t x => (hBounds (t,x) ⟨t.property,mem_univ x⟩).2)
  exact ⟨Φ,hX,hY,hx,hReg,hX₂,hY₁,hBounds,hFaces,hXjets,hYjets⟩

end ChaplyginBlowup.Acoustic
