import ChaplyginBlowup.JacobiMaterialFlowTrace
import ChaplyginBlowup.JacobiMaterialBalanceFiniteTime
import ChaplyginBlowup.JacobiCorrectedSobolevTraceC1
import ChaplyginBlowup.CorrectedTransportWordsC1

/-! Trace the same corrected velocity and material derivative along the
closed physical flow. All tests use the first time derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 10000000 in
/-- Mass material derivative and the two slab Sobolev fields produce the
physical time trace, including its Hilbert trace constant for every derivative.
No time-continuity of the forcing F occurs among the inputs. -/
theorem exists_correctedFlowTrace_of_massMaterialSobolev_closedRates {T a A : ℝ} (hT : 0 < T)
    (ha : 0 < a) (e : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    :
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (y : SpaceTime) := e y.1 y.2
    let Y (y : SpaceTime) := (e y.1).symm y.2
    let ρ (y : SpaceTime) := (c y)⁻¹
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    ContinuousOn X slab → ContinuousOn Y slab → Measurable Y → ContinuousOn ρ slab →
    ContinuousOn (lagrangianMass X ρ) slab →
    ContDiffOn ℝ 1 Y (slabInterior T) → ContDiffOn ℝ 1 c (slabInterior T) →
    ContDiffOn ℝ 1 (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) (slabInterior T) →
    Measurable c → (∀ y ∈ (slabInterior T : Set SpaceTime), 0 < c y) →
    ContinuousOn v (slabInterior T) → ContinuousOn (spatialDivergence v) (slabInterior T) →
    ContinuousOn γ (slabInterior T) → MemLp γ ⊤ μ →
    (∀ (t : I) a, HasDerivWithinAt (fun s => X (s,a)) (v (flowLift X (t,a))) I (t:ℝ)) →
    (∀ (t : I) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) I (t:ℝ)) →
    (∀ y ∈ slab, 0 < lagrangianMass X ρ y) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    (∀ t : I, MeasurePreserving (e t)
      (massMeasure (fun x => lagrangianMass X ρ (t,x))) (massMeasure (fun x => ρ (t,x)))) →
    (∀ y ∈ slab, a ≤ ρ y ∧ ρ y ≤ A) →
    (∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    ∀ {b m : ℕ} (V : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => V l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), V [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2),
    (∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) →
    ∀ (z F : MassSlabL2 T ρ), IsWeakMassMaterialDerivative ρ v z F →
    ∀ {L H L' H' : ℝ}, HasSlabSobolevBounds b m (N z) L H → HasSlabSobolevBounds b m (N F) L' H' →
    ∃ (Z J : List Space → spaceFirstL2 T) (W : List Space → Trace T SpatialL2),
      Z [] = slabSpatialSlices T (N z) ∧ J [] = slabSpatialSlices T (N F) ∧
      HasSpatialWeakDerivativesTo m Z ∧ HasSpatialWeakDerivativesTo m J ∧
      labelTimeSobolevNorm Z b ≤ L ∧ labelTimeSobolevNorm Z m ≤ H ∧
      labelTimeSobolevNorm J b ≤ L' ∧ labelTimeSobolevNorm J m ≤ H' ∧
      (∀ l : List Space, l.length ≤ m → traceToLp hT.le (W l) = (slabSpatialSlices T).symm (Z l)) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧
      (∀ l : List Space, l.length ≤ m →
        let z' := massSpatialWord z Z
        let F' := massSpatialWord F J
        ‖W l‖ ≤ (Real.sqrt a)⁻¹*(lpNorm (z' l) 2 μ / Real.sqrt T+
          Real.sqrt T*lpNorm (fun y => correctedTransportWord v z' F' l y+(γ y/2) • z' l y) 2 μ)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (W []) t x = z (t,x)) := by
  intro I slab X Y ρ γ μ hX hYc hYm hρc hwc hY hc hInvMass hcm hpos hv hDiv hΓc hγ
    hFlow hMass hw hPres hMeasure hRange hWords hvS hcS
    b m V hV hV₀ N hN z F hEq L H L' H' hz hF
  obtain ⟨Z,hZ₀,hZ,hZL,hZH⟩ := hz
  obtain ⟨J,hJ₀,hJ,hJL,hJH⟩ := hF
  have hInt : (slabInterior T : Set SpaceTime) ⊆ slab := fun y hy => ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hUpper : ∀ᵐ y ∂slabVolume T, ρ y ≤ A := (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => (hRange y (hInt hy)).2
  obtain ⟨hZt,hZp⟩ := massSpatialWord_properties hUpper z (N z) (hN z) Z hZ₀ hZ
  obtain ⟨hJt,hJp⟩ := massSpatialWord_properties hUpper F (N F) (hN F) J hJ₀ hJ
  let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hf (t : I) : ContDiff ℝ ∞ (f t) :=
    energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  have hCap := (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := m) le_rfl V f hf hV hV₀).map
    (WithLp.sndL 2 ℝ ℝ Space) hf
  let z' := massSpatialWord z Z
  let F' := massSpatialWord F J
  have hρ : ContDiffOn ℝ 1 ρ (slabInterior T) := hc.inv fun y hy => (hpos y hy).ne'
  have hInside : ∀ᵐ y ∂slabVolume T, y ∈ (slabInterior T : Set SpaceTime) :=
    ae_restrict_mem (slabInterior T).isOpen.measurableSet
  have hCompare := slabVolume_le_massMeasure ha (hInside.mono fun y hy => (hRange y (hInt hy)).1)
  have hγVolume : MemLp γ ⊤ (slabVolume T) :=
    (hγ.smul_measure ENNReal.ofReal_ne_top).mono_measure hCompare
  have hρVolume : MemLp ρ ⊤ (slabVolume T) :=
    memLp_top_of_bound hcm.inv.aestronglyMeasurable A
      (hInside.mono fun y hy => by
        rw [Real.norm_of_nonneg (ha.le.trans (hRange y (hInt hy)).1)]
        exact (hRange y (hInt hy)).2)
  obtain ⟨B',hB',hRep⟩ := hCap [] (by simp)
  let d (t : I) := dist (B' t) 0
  have hd : Continuous d := hB'.dist continuous_const
  obtain ⟨K,hK⟩ := (isCompact_range hd).bddAbove
  have hvVolume : MemLp v ⊤ (slabVolume T) :=
    memLp_top_of_bound (hv.aestronglyMeasurable (slabInterior T).isOpen.measurableSet) K
      (hInside.mono fun y hy => by
        let t : I := ⟨y.1,Ioo_subset_Icc_self hy.1⟩
        have he : B' t y.2 = v y := hRep t y.2
        rw [← he]
        have hBound : ‖B' t‖ ≤ K := by
          rw [BoundedContinuousFunction.norm_def]
          exact hK (mem_range_self t)
        exact ((B' t).norm_coe_le_norm _).trans hBound)
  have hEq' (i : Fin 3) := hEq.componentBalance_contDiffOne hc hcm ha hpos
    (fun y hy => (hRange y (hInt hy)).1) i hρVolume hvVolume hγVolume
  obtain ⟨W,hId,hWords',hBound,_⟩ := exists_sobolevTrace_of_correctedMaterialEquation_contDiffOne hT e
    (v := v) (ρ := ρ) hX hYc hYm hρc hwc hY hρ hInvMass hv hDiv hΓc hγ hFlow hMass hw hPres
    hMeasure ha hRange hWords (fun t ht => hvS ⟨t,Ioo_subset_Icc_self ht⟩) m z' F'
    (fun l => (slabSpatialSlices T).symm (Z l)) (fun l => (slabSpatialSlices T).symm (J l))
    hZt hJt (fun l _ => ⟨(hZp l).1,(hJp l).1⟩)
    (fun l _ => ⟨(hZp l).2,(hJp l).2⟩) hEq'
    (correctedTransportWord_memLp_of_spatialWords hWords hCap hvS z' F' (fun l _ => (hZp l).1) (fun l _ => (hJp l).1))
  refine ⟨Z,J,W,hZ₀,hJ₀,hZ,hJ,hZL,hZH,hJL,hJH,hId,hWords',hBound,?_⟩
  have hBase := hId [] (Nat.zero_le _)
  rw [hZ₀,LinearIsometryEquiv.symm_apply_apply] at hBase
  have hExt := traceToLp_ae hT.le (W [])
  rw [hBase] at hExt
  filter_upwards [hExt,hN z] with t ht hrep
  rw [← ht]
  exact hrep

end ChaplyginBlowup.Acoustic
