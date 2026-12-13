import ChaplyginBlowup.LagrangianMassSpatial
import ChaplyginBlowup.TimeGramProjection
import ChaplyginBlowup.LagrangianSolenoidal

/-! The moving solenoidal range of the mass-normalised flow differential. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Helmholtz

/-- The ordinary weakly divergence-free subspace on fixed labels. -/
abbrev PiolaSolenoidal : Submodule ℝ SpatialL2 := (gradientSpace volume)ᗮ

theorem mem_piolaSolenoidal_iff (u : SpatialL2) :
    u ∈ PiolaSolenoidal ↔ ∀ φ : ScalarTest, (∫ a, ⟪u a, _root_.gradient (φ : Space → ℝ) a⟫) = 0 := by
  rw [← projection_eq_zero_iff_weak_divergence]
  exact (Submodule.starProjection_apply_eq_zero_iff (K := gradientSpace volume)).symm

/-- The restriction of the true normalised flow map to the fixed Piola space. -/
def movingVelocityRange {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ) (t : ℝ) :
    PiolaSolenoidal →L[ℝ] SpatialL2 :=
  (m.normalise t).comp ((f.forward t).comp PiolaSolenoidal.subtypeL)

theorem movingVelocityRange_continuousOn {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ) :
    ContinuousOn (movingVelocityRange f m) (Icc 0 T) :=
  m.normalise_continuous.clm_comp (f.forward_continuous.clm_comp continuousOn_const)

theorem movingVelocityRange_hasDerivAt {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (movingVelocityRange f m)
      ((f.gradient t - m.halfResidual t).comp (movingVelocityRange f m t)) t := by
  have hF := (f.forward_derivative t ht).clm_comp (hasDerivAt_const t PiolaSolenoidal.subtypeL)
  have h := (m.normalise_derivative t ht).clm_comp hF
  simp only [comp_zero, add_zero] at h
  refine h.congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro q
  change -(m.halfResidual t (m.normalise t (f.forward t (q : SpatialL2)))) +
    m.normalise t (f.gradient t (f.forward t (q : SpatialL2))) =
      f.gradient t (m.normalise t (f.forward t (q : SpatialL2))) -
        m.halfResidual t (m.normalise t (f.forward t (q : SpatialL2)))
  rw [m.normalise_commutes f (Ioo_subset_Icc_self ht), sub_eq_add_neg, add_comm]

theorem movingVelocityRange_ae {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (q : PiolaSolenoidal) :
    ∀ᵐ a ∂(volume : Measure Space),
      movingVelocityRange f m t q a = massScaledFlowJacobian X ρ (t,a) ((q : SpatialL2) a) := by
  filter_upwards [m.normalise_ae t ht (f.forward t q), f.forward_ae t ht q] with a hma hfa
  change m.normalise t (f.forward t (q : SpatialL2)) a = _
  rw [hma, hfa]
  simp only [massNormalisationCoefficient, massScaledFlowJacobian, smul_apply, one_apply_eq_self]

theorem movingVelocityRange_gram_isUnit {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hw : ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ a, IsUnit (velocityJacobian X (t,a))) {C : ℝ} (hC : 0 < C)
    (hCbd : ∀ a, ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C) :
    IsUnit (Variational.gramOperator (movingVelocityRange f m t)) := by
  apply Variational.gramOperator_isUnit _ (inv_pos.mpr hC)
  intro q
  apply (inv_mul_le_iff₀ hC).mpr
  change ‖(q : SpatialL2)‖ ≤ C * ‖movingVelocityRange f m t q‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [movingVelocityRange_ae f m ht q] with a ha
  let N := Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)
  have hN := massScaledFlowJacobian_inverse_apply (hw a) (hInv a) ((q : SpatialL2) a)
  rw [ha]
  calc
    _ = ‖N (massScaledFlowJacobian X ρ (t,a) ((q : SpatialL2) a))‖ :=
      congrArg norm hN.symm
    _ ≤ _ := N.le_of_opNorm_le (hCbd a) _

theorem FlowSpatialFamily.piolaSolenoidal_iff {T : ℝ} {X v : SpaceTime → Space}
    (f : FlowSpatialFamily T X v) (z : TimeL2 T SpatialL2) :
    (∀ᵐ t ∂timeMeasure T, f.inverse t (z t) ∈ PiolaSolenoidal) ↔
      ∀ᵐ t ∂timeMeasure T, ∀ φ : ScalarTest,
        (∫ a, ⟪inverseFlowJacobian X (t,a) (z t a), _root_.gradient (φ : Space → ℝ) a⟫) = 0 := by
  apply eventually_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [mem_piolaSolenoidal_iff]
  apply forall_congr'
  intro φ
  have he : (∫ a, ⟪f.inverse t (z t) a, _root_.gradient (φ : Space → ℝ) a⟫) =
      ∫ a, ⟪inverseFlowJacobian X (t,a) (z t a), _root_.gradient (φ : Space → ℝ) a⟫ :=
    integral_congr_ae ((f.inverse_ae t (Ioc_subset_Icc_self ht) (z t)).mono
      fun a ha => congrArg (fun y : Space => ⟪y, _root_.gradient (φ : Space → ℝ) a⟫) ha)
  rw [he]

end ChaplyginBlowup.Acoustic
