import ChaplyginBlowup.AcousticMassAdjointTest
import ChaplyginBlowup.NormalisedMaterialGraph
import ChaplyginBlowup.NormalisedSlabEquivalence
import ChaplyginBlowup.JacobiPhysicalTrace
import ChaplyginBlowup.SpatialFlowMassProjection

/-! The physical time trace used in the proof of (3.74). For a spatial
derivative of z, its material derivative is the differentiated equation
plus the transport commutator. Both are tested against the same field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 4800000 in
/-- The weak material equation produces the continuous Eulerian trace.
The derivative of the square-root-mass pullback contains half of the
relative mass residual, as in the spatial trace formula of the paper. -/
theorem eulerianTrace_of_weakMaterialDerivative {T : ℝ} (hT : 0 < T)
    (e : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (y : SpaceTime) := e y.1 y.2
    let Y (y : SpaceTime) := (e y.1).symm y.2
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    S ⊆ O → S ⊆ U → ContDiffOn ℝ ∞ X O → Measurable X →
    ContDiffOn ℝ ∞ Y U → Measurable Y → ContDiffOn ℝ ∞ v U →
    ContDiffOn ℝ ∞ ρ U → Measurable ρ → (∀ y ∈ U, 0 < ρ y) →
    MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v ∘ flowLift X) O →
    (∀ y ∈ O, 0 < lagrangianMass X ρ y) → MemLp γ ⊤ μ →
    ∀ {m C : ℝ}, 0 < m → (∀ y ∈ S, m ≤ ρ y ∧ ρ y ≤ C) →
    ∀ (r F : SpaceTime → Space), MemLp r 2 μ → MemLp F 2 μ →
    (∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪r y,materialDerivative v (φ : SpaceTime → Space) y+spatialDivergence v y • φ y⟫ ∂slabVolume T)+
      (∫ y, ⟪F y,φ y⟫ ∂slabVolume T) = 0) →
    let H (y : SpaceTime) := F y+(γ y/2) • r y
    ∃ Uᵣ : Trace T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le Uᵣ t x = r (t,x)) ∧
      ‖Uᵣ‖ ≤ (Real.sqrt m)⁻¹*(lpNorm r 2 μ / Real.sqrt T + Real.sqrt T*lpNorm H 2 μ) := by
  intro I S X Y γ μ hS hS' hX hXm hY hYm hv hρ hρm hρpos hMap hODE hw hγb m C hm hρbd
    r F hr hF hWeak H
  have hIS : (slabInterior T : Set SpaceTime) ⊆ S := fun y hy => ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hOs := hIS.trans hS
  have hUs := hIS.trans hS'
  have hwc := lagrangianMass_continuousOn hO hX hρ.continuousOn hMap
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    (hwc.mono hOs).aemeasurable (slabInterior T).isOpen.measurableSet
  have hwp : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y :=
    (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => hw y (hOs hy)
  have hDet (t : ℝ) (ht : t ∈ I) (x : Space) :
      0 < (Piola.jacobian (fun a : Space => X (t,a)) x).det :=
    pos_of_mul_pos_right (hw (t,x) (hS ⟨ht,mem_univ _⟩))
      (hρpos _ (hMap (hS ⟨ht,mem_univ _⟩))).le
  have hPres := measurePreserving_flowLift_mass (T := T) hO hX hXm hOs
    (fun t _ => (e t).bijective) (fun y hy => (hDet y.1 (Ioo_subset_Icc_self hy.1) y.2).le)
    hρm (fun y hy => (hρpos _ (hUs hy)).le)
  have hXY (y : SpaceTime) (_hy : y ∈ (slabInterior T : Set SpaceTime)) :
      flowLift Y (flowLift X y) = y := Prod.ext rfl ((e y.1).symm_apply_apply y.2)
  have hYX (y : SpaceTime) (_hy : y ∈ (slabInterior T : Set SpaceTime)) :
      flowLift X (flowLift Y y) = y := Prod.ext rfl ((e y.1).apply_symm_apply y.2)
  obtain ⟨L,hL⟩ := exists_normalisedSlabL2Equiv hPres hYm hXY hwm hwp
  have hγ := relativeMassResidual_contDiffOn hU hρ hv (fun y hy => (hρpos y hy).ne')
  have hMass : EqOn (materialDerivative v ρ) (fun y => (γ y-spatialDivergence v y)*ρ y) U :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hρpos y hy).ne'
  have ha : MemLp (fun y => γ y/2) ⊤ μ := by
    simpa only [div_eq_mul_inv,mul_comm] using hγb.const_mul ((2:ℝ)⁻¹)
  have hH : MemLp H 2 μ := hF.add (hr.smul ha)
  have hPull := normalisedSlab_rep_toLp hPres hwm hwp L hL hr
  have hRate := normalisedSlab_rep_toLp hPres hwm hwp L hL hH
  have hGraph := normalisedGraph_of_weak_materialEquation hT hO hU hX hY hv hρ hγ hMap hODE hMass
    hOs hUs hXY hYX hw hPres (fun y hy => (hρbd y (hIS hy)).2) hr hH
    (L (hr.toLp r)) (L (hH.toLp H)) hPull hRate
    (weak_materialEquation_halfResidual_of_volumeAdjoint (hv.mono hUs) (hγ.mono hUs)
      hγb (hρ.mono hUs) (fun y hy => (hρpos y (hUs hy)).le)
      (fun y hy => (hρbd y (hIS hy)).2) (hMass.mono hUs) hr hF hWeak)
  let w : H1 (E := SpatialL2) T := ⟨_,hGraph⟩
  have hTraceRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (trace hT w) t x = pullNormalised X ρ r (t,x) := by
    filter_upwards [trace_ae_eq hT w,hPull] with t ht hp
    change L (hr.toLp r) t = traceExtension hT.le (trace hT w) t at ht
    rwa [← ht]
  have hMeasure (t : I) : MeasurePreserving (e t)
      (massMeasure (fun x => lagrangianMass X ρ (t,x))) (massMeasure (fun x => ρ (t,x))) := by
    have hEt : ContDiff ℝ ∞ (e t : Space → Space) :=
      contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => hS ⟨t.property,mem_univ x⟩))
    have hJ (x : Space) : (fderiv ℝ (e t : Space → Space) x).det =
        (Piola.jacobian (fun a : Space => X (t,a)) x).det :=
      spatial_fderiv_det_eq_piola (hEt.differentiable (by simp) x)
    have hWeight : (fun x : Space => lagrangianMass X ρ (t,x)) = fun x =>
        ρ (t,e t x)*(fderiv ℝ (e t : Space → Space) x).det := by
      funext x
      rw [hJ]
      rfl
    rw [hWeight]
    have hρt : Measurable (fun x : Space => ρ ((t:ℝ),x)) :=
      hρm.comp (measurable_const.prodMk measurable_id)
    exact measurePreserving_spatial_mass (X := e t) (ρ := fun x => ρ ((t:ℝ),x)) hEt hρt
      (fun x => (hρpos ((t:ℝ),x) (hS' ⟨t.property,mem_univ x⟩)).le)
      (fun x => by rw [hJ x]; exact (hDet t t.property x).le)
  obtain ⟨V,hV,_,hRep⟩ := exists_eulerianTrace_of_normalisedTrace hT hm X Y ρ
    (hX.continuousOn.mono hS) (hY.continuousOn.mono hS') (hρ.continuousOn.mono hS') (hwc.mono hS)
    (fun y hy => (hρbd y hy).1) (fun y hy => hw y (hS hy)) (fun t : I => e t)
    (fun _ _ => rfl) (fun _ _ => rfl) hMeasure r (trace hT w) hTraceRep
  refine ⟨V,hRep,hV.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hTrace := trace_norm_le hT w
  change ‖trace hT w‖ ≤ ‖L (hr.toLp r)‖ / Real.sqrt T+Real.sqrt T*‖L (hH.toLp H)‖ at hTrace
  simpa only [L.norm_map,Lp.norm_toLp,← toReal_eLpNorm hr.1,← toReal_eLpNorm hH.1] using hTrace

end ChaplyginBlowup.Acoustic
