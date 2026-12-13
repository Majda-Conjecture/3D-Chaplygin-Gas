import ChaplyginBlowup.CorrectedFlowTraceEstimateC1
import ChaplyginBlowup.JacobiMaterialFlowTraceClosedRates
import ChaplyginBlowup.CorrectedPhysicalVelocityTrace

/-! From the mass equation and L² estimates for u-Qg₁ and its derivative
to continuous Sobolev representatives for u-Qg₁ and u on the same slab. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz

set_option maxHeartbeats 7000000 in
theorem exists_velocityTrace_after_materialFlow_closedRates (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ (D : ℝ) (d : ℕ), 0 < D ∧ ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P →
    ∀ m : ℕ, b ≤ m → ∀ (e : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) (c : SpaceTime → ℝ),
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
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    ∀ (A : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => A l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), A [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j A G E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ),
    (∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N g t x = g (t,x)) →
    ∀ (u g₁ F : MassSlabL2 T ρ), IsPhysicalSlabProjection ρ false (N g₁) (N (Q g₁)) →
    let z := u-Q g₁
    IsWeakMassMaterialDerivative ρ v z F →
    ∀ {L H L' H' : ℝ}, HasSlabSobolevBounds b m (N z) L H → HasSlabSobolevBounds b m (N F) L' H' →
    ∀ (S : List Space → Trace T SpatialL2), (∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t)) →
    traceToLp hT.le (S []) = N g₁ →
    ∃ (Z J : List Space → spaceFirstL2 T) (W V U₁ : List Space → Trace T SpatialL2),
      Z [] = slabSpatialSlices T (N z) ∧ J [] = slabSpatialSlices T (N F) ∧
      (∀ l, l.length ≤ m → traceToLp hT.le (W l) = (slabSpatialSlices T).symm (Z l)) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t)) ∧
      (∀ l, U₁ l = W l+V l) ∧ traceToLp hT.le (V []) = N (Q g₁) ∧ traceToLp hT.le (U₁ []) = N u ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (U₁ []) t x = u (t,x)) ∧
      (S [] (leftEndpoint hT.le) = 0 → U₁ [] (leftEndpoint hT.le) = W [] (leftEndpoint hT.le)) ∧
      labelTimeSobolevNorm Z b ≤ L ∧ labelTimeSobolevNorm Z m ≤ H ∧
      labelTimeSobolevNorm J b ≤ L' ∧ labelTimeSobolevNorm J m ≤ H' ∧
      (∀ n, b ≤ n → n ≤ m →
        let uₙ := labelTimeSobolevNorm Z n
        let u₀ := labelTimeSobolevNorm Z b
        let fₙ := labelTimeSobolevNorm J n
        let Cₙ := ‖spatialSobolevTraceSize A n‖*((3:ℝ)^(b+1)*u₀)+
          (1+‖spatialSobolevTraceSize A b‖)*((3:ℝ)^(n+1)*uₙ)
        ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^n*(Real.sqrt P⁻¹)⁻¹*
          (Real.sqrt P*uₙ/Real.sqrt T+Real.sqrt T*(Real.sqrt P*fₙ+
            3*(Real.sqrt P*((2:ℝ)^n*D)*Cₙ)+D*‖spatialSobolevTraceSize G b‖*(Real.sqrt P*uₙ)))) ∧
      ‖spatialSobolevTraceSize U₁ b‖ ≤ (2:ℝ)^b*(‖spatialSobolevTraceSize W b‖+P^d*‖spatialSobolevTraceSize S b‖) ∧
      ‖spatialSobolevTraceSize U₁ m‖ ≤ (2:ℝ)^m*(‖spatialSobolevTraceSize W m‖+
        P^(d*(m+1))*Real.exp (11*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))*
          (‖spatialSobolevTraceSize S m‖+B m*‖spatialSobolevTraceSize S b‖)) := by
  obtain ⟨D,hD,hSize⟩ := exists_correctedFlowTrace_physical_size_bound_of_spatialWords
  obtain ⟨d,hRec⟩ := exists_velocityTrace_of_original_corrected_field b a₀ (by omega)
  refine ⟨D,d,hD,?_⟩
  intro T P hT hP m hbm e v c I slab X Y ρ γ μ hX hYc hYm hρc hwc hY hc hInvMass hcm hpos
    hv hDiv hΓc hγ hFlow hMass hw hPres hMeasure hRange hWords hvS hcS
    A G E hA hG hA₀ hG₀ hγs B hLow N Q hN u g₁ F hQ z hD₁ L H L' H' hz hF S hS hS₀
  have hP₀ := zero_lt_two.trans_le hP
  have hρ (y : SpaceTime) (hy : y ∈ slab) : P⁻¹ ≤ ρ y ∧ ρ y ≤ P := by
    have h := hRange ⟨y.1,hy.1⟩ y.2
    have hCy : 0 < c y := (inv_pos.mpr hP₀).trans_le h.1
    exact ⟨(inv_le_inv₀ hP₀ hCy).mpr h.2,by simpa only [ρ,inv_inv] using (inv_le_inv₀ hCy (inv_pos.mpr hP₀)).mpr h.1⟩
  have hInt : (slabInterior T : Set SpaceTime) ⊆ slab := fun _ hy => ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hρae : ∀ᵐ y ∂slabVolume T, P⁻¹ ≤ ρ y ∧ ρ y ≤ P := (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => hρ y (hInt hy)
  have hAm (n : ℕ) (hn : n ≤ m) (t : I) : HasSpatialWeakDerivativesTo (n+2) (fun l => A l t) :=
    fun l i hl => hA t l i (by omega)
  obtain ⟨Z,J,W,hZ₀,hJ₀,hZ,hJ,hlz,hhz,hlf,hhf,hId,hW,hBound,_⟩ :=
    exists_correctedFlowTrace_of_massMaterialSobolev_closedRates (A := P) hT (inv_pos.mpr hP₀) e
      (v := v) (c := c) hX hYc hYm hρc hwc hY hc hInvMass hcm hpos hv hDiv hΓc hγ
      hFlow hMass hw hPres hMeasure hρ hWords hvS hcS
      A (hAm m le_rfl) hA₀ N hN z F hD₁ hz hF
  have hW₀ := hId [] (Nat.zero_le m)
  rw [hZ₀,LinearIsometryEquiv.symm_apply_apply] at hW₀
  obtain ⟨U₁,V,hU₁,hV,hSum,hV₀,hU₁₀,hRep,hInit,hb',hm'⟩ :=
    hRec hT hP m hbm c γ v hRange A G E hA hG hA₀ hG₀ hvS hcS hγs hLow N Q hN u g₁ hQ W S hW hS hW₀ hS₀
  refine ⟨Z,J,W,V,U₁,hZ₀,hJ₀,hId,hW,hV,hU₁,hSum,hV₀,hU₁₀,hRep,hInit,hlz,hhz,hlf,hhf,?_,hb',hm'⟩
  intro n hbn hnm
  obtain ⟨hZt,hZp⟩ := massSpatialWord_properties (hρae.mono fun _ h => h.2) z (N z) (hN z) Z hZ₀ hZ
  obtain ⟨_,hJp⟩ := massSpatialWord_properties (hρae.mono fun _ h => h.2) F (N F) (hN F) J hJ₀ hJ
  have hHalf : MemLp (fun y => γ y/2) ⊤ μ := by
    simpa only [div_eq_mul_inv,mul_comm] using hγ.const_mul ((2:ℝ)⁻¹)
  exact hSize hT (inv_pos.mpr hP₀) hP₀.le hb hbn v c ρ γ hρae hWords hvS hcS
    A G (hAm n hnm) hA₀ hγs (fun t l i hl => hG t l i (by omega)) hG₀ hHalf
    (massSpatialWord z Z) (massSpatialWord F J) Z J W (fun l i hl => hZt l i (lt_of_lt_of_le hl hnm))
    (fun l _ => hZp l) (fun l _ => hJp l) (fun l hl => hBound l (hl.trans hnm))

end ChaplyginBlowup.Acoustic
