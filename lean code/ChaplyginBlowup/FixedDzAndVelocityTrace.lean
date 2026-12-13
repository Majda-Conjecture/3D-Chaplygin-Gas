import ChaplyginBlowup.CorrectedFixedMaterialFromReadout
import ChaplyginBlowup.CorrectedFlowVelocityFixedClosedRates

/-! At a fixed spatial order, estimate the same corrected material
derivative and recover the closed-time trace of the original velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 10000000 in
theorem exists_fixed_Dz_and_velocityTrace_from_kinematicL2
    {T κ d B Bv G Bmat a R : ℝ} {m n : ℕ} (hT : 0 < T)
    (hκ : 0 < κ) (hd : 0 ≤ d) (hB : 0 ≤ B) (hBv : 0 ≤ Bv) (hG : 0 ≤ G)
    (hn : 4 ≤ n) (hm : m+2 ≤ n) (hBmat : 0 ≤ Bmat)
    (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) (c : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (y : SpaceTime) := Φ y.1 y.2
    let Y (y : SpaceTime) := (Φ y.1).symm y.2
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
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (flowLift X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,x))
      (γ (flowLift X (t,x))*lagrangianMass X ρ (t,x)) I (t:ℝ)) →
    (∀ y ∈ slab, 0 < lagrangianMass X ρ y) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    (∀ t : I, MeasurePreserving (Φ t)
      (massMeasure (fun x => lagrangianMass X ρ (t,x))) (massMeasure (fun x => ρ (t,x)))) →
    (∀ y ∈ slab, κ ≤ ρ y ∧ ρ y ≤ d) →
    (∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Bg l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ (k : Fin 3) (w : List (Fin 3)), w ≠ [] → w.length ≤ m →
      let a := orderedDerivative (spacetimeSpatialWord (w.map axis)) (fun y => v y k)
      MemLp a ∞ μ ∧ ∀ᵐ y ∂μ, ‖a y‖ ≤ Bv) →
    (∀ᵐ y ∂μ, ‖γ y/2‖ ≤ G) →
    let A (t : I) (l : List Space) := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
    (∀ (t : I) (l : List Space), l.length ≤ m → MemLp (A t l) ∞ (volume : Measure Space)) →
    (∀ (t : I) (l : List Space), l.length < m →
      ContDiff ℝ 1 (A t l) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (A t l) x‖ ≤ D) →
    (∀ l : List Space, l.length ≤ m → ∀ (s : I) (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝 s, ∀ x, ‖A t l x-A s l x‖ ≤ ε) →
    (∀ (t : I) (l : List (Fin 3)), l ≠ [] → l.length ≤ m → ∀ᵐ x ∂volume, ‖A t (l.map axis) x‖ ≤ B) →
    ∀ (hA : MemLp (velocityJacobian v) ∞ μ)
      (hW : MemLp (fun y => ⟪v y,conjugatingLogGradient a R y.2⟫ • (1 : Space →L[ℝ] Space)) ∞ μ)
      (hΓ : MemLp (fun y => γ y/2) ∞ μ),
    ∀ (K : CorrectedVelocityMatrix → List Space → SpaceTime → Space →L[ℝ] Space),
      (∀ k, FinitePiolaSpatialCoefficients T n (K k)) →
      (∀ k y, y ∈ (slabInterior T : Set SpaceTime) → K k [] y = k.field a R v γ y) →
      (∀ k (l : List (Fin 3)), l.length ≤ m → ∀ᵐ y ∂labelSlabMeasure T, ‖K k (l.map axis) y‖ ≤ Bmat) →
    ∀ (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ), IsSliceSolenoidalProjection ρ Q →
    ∀ (G₀ G₁ u : MassSlabL2 T ρ),
    let Avel := operatorFieldOnL2 μ (hA.toLp (velocityJacobian v))
    let Bvel := operatorFieldOnL2 μ (hW.toLp _)
    let S : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
    let D := operatorFieldOnL2 μ ((S.comp_memLp' hΓ).toLp _)
    let z := u-Q G₁
    let H := (Avel-D-D) z
    let F := Q (G₀-Avel.adjoint (G₁-Q G₁)-(Avel-Bvel) (z+Q G₁))+(H-Q H)
    IsWeakMassMaterialDerivative ρ v z F →
    ∀ (U₀ Uv : List Space → spaceFirstL2 T) (U₁ : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U₀ → HasSpatialWeakDerivativesTo m Uv →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (U₀ []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Uv []) t x = u (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, traceExtension hT.le (U₁ []) t x = G₁ (t,x)) →
    ∀ {Dv : ℝ}, labelTimeSobolevNorm Uv m ≤ Dv →
    let C := (1+(2:ℝ)^m*B/κ)^m*((κ+d)/κ)
    let Cp := (2:ℝ)^m*(1+C)*(3:ℝ)^(m+1)
    let Cm := (2:ℝ)^m*(1+(2:ℝ)^m)*Bmat
    let E := 2*max ((2:ℝ)^m) (max Cp Cm)
    let L := Dv+labelTimeSobolevNorm U₀ m+(2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖)
    let Lz := Real.sqrt d*(E^2*L)
    let LD := Real.sqrt d*(E^8*L)
    ∃ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2) (W V U : List Space → Trace T SpatialL2),
      (∀ f, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, N f t x = f (t,x)) ∧
      HasSlabSobolevBounds m m (N F) (E^8*L) (E^8*L) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧ traceToLp hT.le (W []) = N z ∧
      traceToLp hT.le (V []) = N (Q G₁) ∧ (∀ l, U l = W l+V l) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = u (t,x)) ∧
      (U₁ [] (leftEndpoint hT.le) = 0 → U [] (leftEndpoint hT.le) = W [] (leftEndpoint hT.le)) ∧
      ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*((2:ℝ)^m*(Real.sqrt κ)⁻¹*
        (Lz/Real.sqrt T+Real.sqrt T*(LD+(3*(2:ℝ)^m*Bv+G)*Lz))+(2:ℝ)^m*C*‖spatialSobolevTraceSize U₁ m‖) := by
  intro I slab X Y ρ γ μ hX hY hYm hρc hMassC hYd hc hMassInv hcm hPos hv hDiv hγc hγ
    hODE hRate hMassPos hPres hChange hRange hWord hvS hcS hρS Bg hBg hBg₀ hVcap hΓcap
    A hA hAder hAt hAcap hAv hW hΓ K hK hKeq hKcap Q hQ G₀ G₁ u Avel Bvel S D z H F hDz
    U₀ Uv U₁ hU₀ hUv hU₁ hU₀r hUvr hU₁r Dv hDv C Cp Cm E L Lz LD
  have hRan (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : κ ≤ ρ (t,x) ∧ ρ (t,x) ≤ d :=
    hRange (t,x) ⟨Ioo_subset_Icc_self ht,mem_univ x⟩
  obtain ⟨N,hN,hProj,hSource,hz,hF⟩ := exists_fixed_materialSobolev_from_kinematic_readout hn hm hκ hd hB hBmat
    v ρ γ (fun t ht => hρS ⟨t,Ioo_subset_Icc_self ht⟩) hRan
    (fun t ht => hA ⟨t,Ioo_subset_Icc_self ht⟩)
    (fun t ht => hAder ⟨t,Ioo_subset_Icc_self ht⟩)
    (fun t ht => hAcap ⟨t,Ioo_subset_Icc_self ht⟩)
    Q hQ hAv hW hΓ K hK hKeq hKcap hT G₀ G₁ u U₀ Uv U₁ hU₀ hUv hU₁ hU₀r hUvr hU₁r hDv
  obtain ⟨W,V,U,hW₁,hW₀,hV₀,hAdd,hU,hUr,hStart,hSize⟩ :=
    exists_fixed_velocityTrace_after_materialFlow_closedRates hT hκ hd hB hBv hG Φ v c
      hX hY hYm hρc hMassC hYd hc hMassInv hcm hPos hv hDiv hγc hγ
      hODE hRate hMassPos hPres hChange hRange hWord hvS hcS hρS Bg hBg hBg₀ hVcap hΓcap
      hA hAder hAt hAcap N Q hN u G₁ F hProj hDz hz hF U₁ hU₁ hSource
  exact ⟨N,W,V,U,hN,hF,hW₁,hW₀,hV₀,hAdd,hU,hUr,hStart,hSize⟩

end ChaplyginBlowup.Acoustic
