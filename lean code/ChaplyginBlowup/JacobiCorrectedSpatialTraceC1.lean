import ChaplyginBlowup.AcousticMassAdjointC1
import ChaplyginBlowup.JacobiCorrectedSpatialTrace

/-! The physical time trace for the actual flow uses continuous space
derivatives and the first material derivative of the pullback. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 11000000 in
theorem eulerianTrace_of_weakMaterialDerivative_contDiffOne {T : ℝ} (hT : 0 < T)
    (e : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space} {ρ : SpaceTime → ℝ} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (y : SpaceTime) := e y.1 y.2
    let Y (y : SpaceTime) := (e y.1).symm y.2
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    ContinuousOn X S → ContinuousOn Y S → Measurable Y → ContinuousOn ρ S →
    ContinuousOn (lagrangianMass X ρ) S →
    ContDiffOn ℝ 1 Y (slabInterior T) → ContDiffOn ℝ 1 ρ (slabInterior T) →
    ContDiffOn ℝ 1 (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) (slabInterior T) →
    ContinuousOn v (slabInterior T) → ContinuousOn (spatialDivergence v) (slabInterior T) →
    ContinuousOn γ (slabInterior T) → MemLp γ ⊤ μ →
    (∀ (t : I) a, HasDerivWithinAt (fun s => X (s,a)) (v (flowLift X (t,a))) I (t:ℝ)) →
    (∀ (t : I) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) I (t:ℝ)) →
    (∀ y ∈ S, 0 < lagrangianMass X ρ y) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    (∀ t : I, MeasurePreserving (e t)
      (massMeasure (fun x => lagrangianMass X ρ (t,x))) (massMeasure (fun x => ρ (t,x)))) →
    ∀ {m C : ℝ}, 0 < m → (∀ y ∈ S, m ≤ ρ y ∧ ρ y ≤ C) →
    ∀ (r F : SpaceTime → Space), MemLp r 2 μ → MemLp F 2 μ →
    (∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪r y,materialDerivative v (φ : SpaceTime → Space) y+spatialDivergence v y • φ y⟫ ∂slabVolume T)+
      (∫ y, ⟪F y,φ y⟫ ∂slabVolume T) = 0) →
    let H (y : SpaceTime) := F y+(γ y/2) • r y
    ∃ Uᵣ : Trace T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le Uᵣ t x = r (t,x)) ∧
      ‖Uᵣ‖ ≤ (Real.sqrt m)⁻¹*(lpNorm r 2 μ / Real.sqrt T + Real.sqrt T*lpNorm H 2 μ) := by
  intro I S X Y γ μ hXc hYc hYm hρc hwc hY hρ hM hv hDiv hγ hγb hODE hRate hw hPres hMeasure
    m C hm hρbd r F hr hF hWeak H
  have hIS : (slabInterior T : Set SpaceTime) ⊆ S := fun y hy => ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    (hwc.mono hIS).aemeasurable (slabInterior T).isOpen.measurableSet
  have hwp : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y :=
    (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => hw y (hIS hy)
  have hXY (y : SpaceTime) (_hy : y ∈ (slabInterior T : Set SpaceTime)) :
      flowLift Y (flowLift X y) = y := Prod.ext rfl ((e y.1).symm_apply_apply y.2)
  have hYX (y : SpaceTime) (_hy : y ∈ (slabInterior T : Set SpaceTime)) :
      flowLift X (flowLift Y y) = y := Prod.ext rfl ((e y.1).apply_symm_apply y.2)
  obtain ⟨L,hL⟩ := exists_normalisedSlabL2Equiv hPres hYm hXY hwm hwp
  have hMass : EqOn (materialDerivative v ρ) (fun y => (γ y-spatialDivergence v y)*ρ y) (slabInterior T) :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hm.trans_le (hρbd y (hIS hy)).1).ne'
  have ha : MemLp (fun y => γ y/2) ⊤ μ := by
    simpa only [div_eq_mul_inv,mul_comm] using hγb.const_mul ((2:ℝ)⁻¹)
  have hH : MemLp H 2 μ := hF.add (hr.smul ha)
  have hPull := normalisedSlab_rep_toLp hPres hwm hwp L hL hr
  have hRateGraph := normalisedSlab_rep_toLp hPres hwm hwp L hL hH
  have hGraph := normalisedGraph_of_weak_materialEquation_contDiffOne hT (hXc.mono hIS) hY hv hγ
    (hwc.mono hIS) hM hODE hRate hXY hYX (fun y hy => hw y (hIS hy)) hPres
    (fun y hy => (hρbd y (hIS hy)).2) hr hH (L (hr.toLp r)) (L (hH.toLp H)) hPull hRateGraph
    (weak_materialEquation_halfResidual_of_volumeAdjoint_contDiffOne hv hDiv hγ hγb hρ hm
      (fun y hy => hρbd y (hIS hy)) hMass hr hF hWeak)
  let w : H1 (E := SpatialL2) T := ⟨_,hGraph⟩
  have hTraceRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (trace hT w) t x = pullNormalised X ρ r (t,x) := by
    filter_upwards [trace_ae_eq hT w,hPull] with t ht hp
    change L (hr.toLp r) t = traceExtension hT.le (trace hT w) t at ht
    rwa [← ht]
  obtain ⟨V,hV,_,hRep⟩ := exists_eulerianTrace_of_normalisedTrace hT hm X Y ρ
    hXc hYc hρc hwc
    (fun y hy => (hρbd y hy).1) hw (fun t : I => e t)
    (fun _ _ => rfl) (fun _ _ => rfl) hMeasure r (trace hT w) hTraceRep
  refine ⟨V,hRep,hV.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hTrace := trace_norm_le hT w
  change ‖trace hT w‖ ≤ ‖L (hr.toLp r)‖ / Real.sqrt T+Real.sqrt T*‖L (hH.toLp H)‖ at hTrace
  simpa only [L.norm_map,Lp.norm_toLp,← toReal_eLpNorm hr.1,← toReal_eLpNorm hH.1] using hTrace

end ChaplyginBlowup.Acoustic
