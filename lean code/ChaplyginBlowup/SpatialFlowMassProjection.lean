import ChaplyginBlowup.SpatialMassProjection
import ChaplyginBlowup.LagrangianTestPullback

/-! The spatial mass projector associated with the actual spacetime flow. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Matrix ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Helmholtz Variational

theorem spatial_fderiv_det_eq_piola {X : Space → Space} {a : Space} (hX : DifferentiableAt ℝ X a) :
    (fderiv ℝ X a).det = (Piola.jacobian X a).det := by
  rw [Piola.jacobian_eq_matrix hX]
  change (fderiv ℝ X a).toLinearMap.det =
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ X a).toLinearMap).det
  rw [LinearMap.det_toMatrix]

set_option maxHeartbeats 3950000 in
/-- At each interior time, the moving Gram projection is the actual mass
Helmholtz complement under the physical flow isometry. -/
theorem exists_flowMassProjectionAt_of_spatial_contDiff {T t : ℝ} (ht : t ∈ Icc 0 T)
    {X Y v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hA : ContDiff ℝ ∞ (fun a : Space => X (t,a)))
    (hB : ContDiff ℝ ∞ (fun x : Space => Y (t,x)))
    (hρt : ContDiff ℝ ∞ (fun x : Space => ρ (t,x)))
    (hXY : ∀ a : Space, flowLift Y (flowLift X (t,a)) = (t,a))
    (hYX : ∀ x : Space, flowLift X (flowLift Y (t,x)) = (t,x))
    (hρ₀ : ∀ x, 0 < ρ (t,x)) (hw : ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ a, IsUnit (velocityJacobian X (t,a))) {C : ℝ} (hC : 0 < C)
    (hCbd : ∀ a, ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ) :
    ∃ L : Fields (massMeasure (fun x => ρ (t,x))) ≃ₗᵢ[ℝ] SpatialL2,
      (∀ (h : Space → Space) (hh : MemLp h 2 (massMeasure (fun x => ρ (t,x)))),
        ∀ᵐ a ∂(volume : Measure Space),
          L (hh.toLp h) a = Real.sqrt (lagrangianMass X ρ (t,a)) • h (X (t,a))) ∧
      ∀ H, gramProjection (movingVelocityRange f m t) (L H) =
        L (H - projection (massMeasure (fun x => ρ (t,x))) H) := by
  let φ (a : Space) := X (t,a)
  let ψ (x : Space) := Y (t,x)
  let ρt (x : Space) := ρ (t,x)
  let w (a : Space) := lagrangianMass X ρ (t,a)
  let e : Space ≃ₜ Space :=
    { toFun := φ
      invFun := ψ
      left_inv := fun a => congrArg Prod.snd (hXY a)
      right_inv := fun x => congrArg Prod.snd (hYX x)
      continuous_toFun := hA.continuous
      continuous_invFun := hB.continuous }
  have hD (a : Space) : velocityJacobian X (t,a) = fderiv ℝ (e : Space → Space) a := rfl
  have hDw (a : Space) : w a = ρt (e a) * (fderiv ℝ (e : Space → Space) a).det := by
    change w a = ρt (φ a) * (fderiv ℝ φ a).det
    rw [spatial_fderiv_det_eq_piola (hA.differentiable (by simp) a)]
    rfl
  have hwd : Continuous w := by
    rw [funext hDw]
    exact (hρt.continuous.comp e.continuous).mul
      (ContinuousLinearMap.continuous_det.comp (hA.continuous_fderiv (by simp)))
  have hDet (a : Space) : 0 ≤ (fderiv ℝ (e : Space → Space) a).det := by
    have h := hw a
    change 0 < w a at h
    rw [hDw] at h
    exact (pos_of_mul_pos_right h (hρ₀ (e a)).le).le
  have hPres : MeasurePreserving e (massMeasure w) (massMeasure ρt) := by
    simp only [funext hDw]
    exact measurePreserving_spatial_mass (X := e) hA hρt.continuous.measurable (fun x => (hρ₀ x).le) hDet
  have hJ (a : Space) : IsUnit (fderiv ℝ (e : Space → Space) a) := hD a ▸ hInv a
  have hU (q : PiolaSolenoidal) :
      ∀ᵐ a ∂(volume : Measure Space), movingVelocityRange f m t q a =
        (Real.sqrt (w a))⁻¹ • fderiv ℝ (e : Space → Space) a ((q : SpatialL2) a) := by
    filter_upwards [movingVelocityRange_ae f m ht q] with a ha
    simpa only [massScaledFlowJacobian, smul_apply, hD a, w] using ha
  have hCb (a : Space) : ‖Real.sqrt (w a) • Ring.inverse (fderiv ℝ (e : Space → Space) a)‖ ≤ C := by
    simpa only [inverseFlowJacobian, hD a, w] using hCbd a
  obtain ⟨L,hL,hProject⟩ := gramProjection_eq_normalisedMassSolenoidal (X := e) hA hB hρt.continuous hwd hw hPres hJ
    (movingVelocityRange f m t) (movingVelocityRange_gram_isUnit f m ht hw hInv hC hCbd) hU hCb
  refine ⟨L,?_,hProject⟩
  intro h hh
  have hAC : (volume : Measure Space) ≪ massMeasure w :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp_aemeasurable hwd.aemeasurable)
      (Eventually.of_forall fun a => (ENNReal.ofReal_pos.mpr (hw a)).ne')
  filter_upwards [hL (hh.toLp h), hAC.ae_le (hPres.quasiMeasurePreserving.ae hh.coeFn_toLp)]
    with a ha hb
  exact ha.trans (congrArg (fun b : Space => Real.sqrt (w a) • b) hb)


theorem exists_flowMassProjectionAt {T t : ℝ} (ht : t ∈ Icc 0 T)
    {O U : Set SpaceTime} (hO : IsOpen O)
    {X Y v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiffOn ℝ ∞ Y U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hOs : ∀ a : Space, (t,a) ∈ O) (hUs : ∀ x : Space, (t,x) ∈ U)
    (hmap : MapsTo (flowLift X) O U)
    (hXY : ∀ a : Space, flowLift Y (flowLift X (t,a)) = (t,a))
    (hYX : ∀ x : Space, flowLift X (flowLift Y (t,x)) = (t,x))
    (hρ₀ : ∀ x, 0 < ρ (t,x)) (hw : ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ a, IsUnit (velocityJacobian X (t,a))) {C : ℝ} (hC : 0 < C)
    (hCbd : ∀ a, ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ) :
    ∃ L : Fields (massMeasure (fun x => ρ (t,x))) ≃ₗᵢ[ℝ] SpatialL2,
      (∀ (h : Space → Space) (hh : MemLp h 2 (massMeasure (fun x => ρ (t,x)))),
        ∀ᵐ a ∂(volume : Measure Space),
          L (hh.toLp h) a = Real.sqrt (lagrangianMass X ρ (t,a)) • h (X (t,a))) ∧
      ∀ H, gramProjection (movingVelocityRange f m t) (L H) =
        L (H - projection (massMeasure (fun x => ρ (t,x))) H) := by
  have hA : ContDiff ℝ ∞ (fun a : Space => X (t,a)) := contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun a _ => hOs a))
  have hB : ContDiff ℝ ∞ (fun x : Space => Y (t,x)) := contDiffOn_univ.mp (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => hUs x))
  have hρt : ContDiff ℝ ∞ (fun x : Space => ρ (t,x)) := contDiffOn_univ.mp (hρ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => hUs x))
  exact exists_flowMassProjectionAt_of_spatial_contDiff ht hA hB hρt hXY hYX hρ₀ hw hInv hC hCbd f m

end ChaplyginBlowup.Acoustic
