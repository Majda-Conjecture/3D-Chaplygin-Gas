import ChaplyginBlowup.FixedDzAndVelocityTrace
import ChaplyginBlowup.FixedSoundDensityProjectionData
import ChaplyginBlowup.JacobiFixedKinematicL2FromDoubleSources
import ChaplyginBlowup.JacobiSameVelocityMaterialEquation

/-! Fixed-order counterpart of the high-order velocity recovery. The
physical velocity and both displacement readouts all come from the
same original Jacobi displacement driven by the actual double source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz

set_option maxRecDepth 5000 in
set_option maxHeartbeats 30000000 in
theorem OrdinaryJacobiSolution.exists_fixedVelocity_from_actualDoubleSourceC1
    (b a : ℕ) (hb : 4 ≤ b) :
    ∃ (d₀ : ℕ) (C K Kread Cρ : ℝ), 0 < C ∧ 0 < K ∧ 0 < Kread ∧ 0 < Cρ ∧
    ∀ {T P aᵥ R aₚ k κ Cv Cβ Jmax : ℝ} (hT : 0 < T), 2 ≤ P →
    0 ≤ aₚ → 0 ≤ k → 0 < κ → 0 < Cv → 0 ≤ Cβ → 0 ≤ Jmax →
    Cv ≤ P^a → κ⁻¹ ≤ P^a → 1+aₚ*Jmax ≤ P^a → 1+T/Real.pi ≤ P^a →
    ∀ {m : ℕ}, 1 ≤ m → m ≤ b →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (t : ℝ) := (Φ t).symm
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let S := slabSpatialSlices T
    let O := slabInterior T
    Measurable X → Measurable (fun z : SpaceTime => Y z.1 z.2) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (Φ z.1 : Space → Space) z.2) O) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (Y z.1 : Space → Space) z.2) O) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (fun x => v (z.1,x)) z.2) O) →
    (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ {dx dy Jx Jy Lx Ly : ℝ}, 0 < dx → 0 < dy → 0 ≤ Jx → 0 ≤ Jy →
    let Geom (F : ℝ → Space ≃ₜ Space) (d J L : ℝ) :=
      ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (F t : Space → Space) ∧
        (∀ x, d ≤ (fderiv ℝ (F t : Space → Space) x).det) ∧
        (volume : Measure Space).map (F t) ≤ ENNReal.ofReal J • volume ∧
        ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (F t : Space → Space) x‖ ≤ L^i
    Geom Φ dx Jx Lx → Geom Y dy Jy Ly →
    ∀ {c βseed : SpaceTime → ℝ},
    let ρ (y : SpaceTime) := (c y)⁻¹
    let β (y : SpaceTime) := ⟪v y,conjugatingLogGradient aᵥ R y.2⟫
    ∀ {F : MassSlabL2 T ρ} (sol : OrdinaryJacobiSolution X v ρ βseed F),
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => β (t,x))) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (fun x => ρ (z.1,x)) z.2) O) →
    (∀ h, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ h (fun x => β (z.1,x)) z.2) O) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    (∀ t ∈ I, ∀ x, 0 < lagrangianMass X ρ (t,x)) →
    let γ := relativeMassResidual ρ v
    let slab := I ×ˢ (univ : Set Space)
    let Ymap (y : SpaceTime) := Y y.1 y.2
    ContinuousOn X slab → ContinuousOn Ymap slab → ContinuousOn ρ slab →
    ContinuousOn (lagrangianMass X ρ) slab →
    ContDiffOn ℝ 1 Ymap O → ContDiffOn ℝ 2 v O → ContDiffOn ℝ 2 c O →
    ContDiffOn ℝ 1 (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) O →
    Measurable c → ContinuousOn (spatialDivergence v) O → ContinuousOn γ O →
    MemLp γ ∞ (slabMassMeasure T ρ) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (flowLift X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,x))
      (γ (flowLift X (t,x))*lagrangianMass X ρ (t,x)) I (t:ℝ)) →
    (∀ t : I, MeasurePreserving (Φ t)
      (massMeasure (fun x => lagrangianMass X ρ (t,x))) (massMeasure (fun x => ρ (t,x)))) →
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) O) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, let y := flowLift X (t,x)
      jacobiCurvature ρ v y = γ y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y)) →
    ∀ (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ),
    (∀ t ∈ I, ∀ x, IsUnit (velocityJacobian X (t,x))) →
    (∀ t ∈ I, ∀ x, ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ Cv) →
    ∀ (Kop B : SlabEndomorphism T),
    ActsAsSlabCoefficient Kop (jacobiCurvature ρ v ∘ flowLift X) →
    (∀ p : TimeL2 T SpatialL2, ⟪Kop p,p⟫ ≤ k*‖p‖^2) →
    ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖β (flowLift X (t,x)) • velocityJacobian v (flowLift X (t,x))‖ ≤ Cβ) →
    (∀ z : Graph T SpatialL2, z ∈ H10 T → ‖sol.massScaling z.fst‖ ≤ aₚ*‖sol.massScaling z.snd‖) →
    κ ≤ 1-k*aₚ^2-‖B‖*aₚ-Cβ*aₚ^2 →
    let M := massScaledFlowJacobian X ρ
    let Av := velocityJacobian v ∘ flowLift X
    let Dr (z : SpaceTime) := Av z-(Av z).adjoint+β (flowLift X z) • 1
    let Read (z : SpaceTime) := (lagrangianMass X ρ z)⁻¹ • velocityJacobian X z
    MemLp M ∞ (labelSlabMeasure T) → MemLp Av ∞ (labelSlabMeasure T) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖Av (t,x)‖ ≤ Jmax) →
    MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ) →
    ∀ {Nsrc Nmat Nread : ℝ}, 0 < Nsrc → 0 < Nmat → Nmat ≤ P^a → 0 ≤ Nread →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) (b+2) Nsrc ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (Av (t,x))) (b+2) Nsrc) →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) (b+2) Nmat ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (Dr (t,x))) (b+2) Nmat) →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (Read (t,x)-1)) (b+2) Nread) →
    MemLp (fun y => β y • (1 : Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ) →
    MemLp (fun y => γ y/2) ∞ (slabMassMeasure T ρ) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Bg l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ {Nc Bv Bγ Bmat : ℝ}, 0 < Nc → 0 ≤ Bv → 0 ≤ Bγ → 0 ≤ Bmat →
    (∀ (t : I) j, j ≤ b+2 →
      MemLp (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 volume ≤ Nc) →
    (∀ (k : Fin 3) (w : List (Fin 3)), w ≠ [] → w.length ≤ m →
      let a := orderedDerivative (spacetimeSpatialWord (w.map axis)) (fun y => v y k)
      MemLp a ∞ (slabMassMeasure T ρ) ∧ ∀ᵐ y ∂slabMassMeasure T ρ, ‖a y‖ ≤ Bv) →
    (∀ᵐ y ∂slabMassMeasure T ρ, ‖γ y/2‖ ≤ Bγ) →
    ∀ (Cmat : CorrectedVelocityMatrix → List Space → SpaceTime → Space →L[ℝ] Space),
    (∀ k, FinitePiolaSpatialCoefficients T (b+2) (Cmat k)) →
    (∀ k y, y ∈ (O : Set SpaceTime) → Cmat k [] y = k.field aᵥ R v γ y) →
    (∀ k (l : List (Fin 3)), l.length ≤ m → ∀ᵐ y ∂labelSlabMeasure T, ‖Cmat k (l.map axis) y‖ ≤ Bmat) →
    ∀ (G₀ G₁ : MassSlabL2 T ρ), solvesJacobiLabel X v ρ β G₀ G₁ sol.displacement →
    ∀ (U₀ : List Space → spaceFirstL2 T) (U₁ : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U₀ → (∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (U₀ []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (U₁ []) t x = G₁ (t,x)) →
    let Fflow (J L : ℝ) := (2:ℝ)^m*(((m.factorial:ℝ)*(max 1 L)^m)*J^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m))*(3:ℝ)^(m+1)
    let Fmat (B : ℝ) := (2:ℝ)^m*(1+(2:ℝ)^m)*B
    let Csrc := (1+(2:ℝ)^m)*Fmat (1+C*(K*(1+(2:ℝ)^(b+2)*Nsrc)*Nsrc))*Fflow Jx Lx
    let Cread := Fflow Jy Ly*Fmat (1+Kread*Nread)
    let H := labelTimeSobolevNorm U₀ m+(2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖)
    let bound := Cread*(P^d₀*(Csrc*H))
    let Bρ := Cρ*(P^(4*(b+3))*Real.exp (8*((b:ℝ)+3)^3)*Nc)
    let Cproj := (1+(2:ℝ)^m*Bρ/P⁻¹)^m*((P⁻¹+P)/P⁻¹)
    let E := 2*max ((2:ℝ)^m) (max ((2:ℝ)^m*(1+Cproj)*(3:ℝ)^(m+1)) (Fmat Bmat))
    let L := bound+labelTimeSobolevNorm U₀ m+(2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖)
    let Lz := Real.sqrt P*(E^2*L)
    let LD := Real.sqrt P*(E^8*L)
    let Zsize := (2:ℝ)^m*(Real.sqrt P⁻¹)⁻¹*
      (Lz/Real.sqrt T+Real.sqrt T*(LD+(3*(2:ℝ)^m*Bv+Bγ)*Lz))
    ∃ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (Dz : MassSlabL2 T ρ)
      (W V U : List Space → Trace T SpatialL2) (rate disp : List Space → spaceFirstL2 T),
      let z := sol.velocity-Q G₁
      (∀ f, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, N f t x = f (t,x)) ∧
      IsSliceSolenoidalProjection ρ Q ∧ IsWeakMassMaterialDerivative ρ v z Dz ∧
      HasSlabSobolevBounds m m (N Dz) (E^8*L) (E^8*L) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧ traceToLp hT.le (W []) = N z ∧
      traceToLp hT.le (V []) = N (Q G₁) ∧ (∀ l, U l = W l+V l) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = sol.velocity (t,x)) ∧
      (U₁ [] (leftEndpoint hT.le) = 0 → U [] (leftEndpoint hT.le) = W [] (leftEndpoint hT.le)) ∧
      HasSpatialWeakDerivativesTo m rate ∧ HasSpatialWeakDerivativesTo m disp ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (rate []) t x =
        sol.kinematics.Dξ (t,x)-γ (t,x) • sol.kinematics.ξ (t,x) ∧
        S.symm (disp []) t x = sol.kinematics.ξ (t,x)) ∧
      ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*(Zsize+(2:ℝ)^m*Cproj*‖spatialSobolevTraceSize U₁ m‖) ∧
      labelTimeSobolevNorm rate m ≤ (2:ℝ)^m*(bound+Fmat Bmat*((T/Real.pi)*bound)) ∧
      labelTimeSobolevNorm disp m ≤ (T/Real.pi)*bound := by
  obtain ⟨d₀,C,K,Kread,hC,hK,hKread,hKinematic⟩ :=
    OrdinaryJacobiSolution.exists_fixed_kinematicL2_from_physicalDoubleSourceC1 b a hb
  obtain ⟨Cρ,hCρ,hProjection⟩ := exists_fixedSoundDensity_projectionData
  refine ⟨d₀,C,K,Kread,Cρ,hC,hK,hKread,hCρ,?_⟩
  intro T P aᵥ R aₚ k κ Cv Cβ Jmax hT hP ha hk hκ hCv hCβ hJmax hCvP hκP hJmaxP hTp
    m hm hmb Φ v X Y I τ S O hXm hYm hXj hYj hvj hXs hvs dx dy Jx Jy Lx Ly
    hdx hdy hJx hJy Geom hGX hGY c βseed ρ β F sol hcs hβs hρj hβj hPres hWm hWp hw γ
    slab Ymap hX hY hρc hMassC hYd hv hc hMassInv hcm hDiv hγc hγ hODE hRate hChange hWord hcRan
    hCurv flow mass hInv hInvCap Kop B hKop hKv hB hBdr hPon hκm M Av Dr Read hMm hAv hAvmax hVel
    Nsrc Nmat Nread hNs hNm hNmP hNr hSrc hMat hRead
    hW hΓ Bg hBg hBg₀ Nc Bv Bγ Bmat hNc hBv hBγ hBmat hNcBound hVcap hΓcap Cmat hKmat hKmatEq hKmatCap
    G₀ G₁ hTwo U₀ U₁ hU₀ hU₁ hU₀r hU₁r Fflow Fmat Csrc Cread H bound Bρ Cproj E L Lz LD Zsize
  obtain ⟨hρs,hRange,hA,hAder,hAt,hAcap⟩ := hProjection hP hNc hmb c v hcRan hcs hvs Bg hBg hBg₀ hNcBound
  have hP₀ := zero_lt_two.trans_le hP
  have hO : (slabInterior T : Set SpaceTime) ⊆ slab := fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hRangeSlab (y : SpaceTime) (hy : y ∈ slab) : P⁻¹ ≤ ρ y ∧ ρ y ≤ P := hRange ⟨y.1,hy.1⟩ y.2
  have hρLow : ∀ᵐ y ∂slabVolume T, P⁻¹ ≤ ρ y :=
    (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => (hRangeSlab y (hO hy)).1
  have hCpos (y : SpaceTime) (hy : y ∈ (O : Set SpaceTime)) : 0 < c y :=
    (inv_pos.mpr hP₀).trans_le (hcRan ⟨y.1,(hO hy).1⟩ y.2).1
  have hρpos (y : SpaceTime) (hy : y ∈ (O : Set SpaceTime)) : 0 < ρ y := inv_pos.mpr (hCpos y hy)
  have hρ : ContDiffOn ℝ 2 ρ O := hc.inv fun y hy => (hCpos y hy).ne'
  have hCapρ : 0 ≤ Bρ := by dsimp only [Bρ]; positivity
  obtain ⟨Uv,rate,disp,hUv,hDr,hDisp,hUvr,hKinematicRep,hUvn,hRateBound,hDispBound⟩ :=
    hKinematic hT hP ha hk hκ hCv hCβ hJmax hCvP hκP hJmaxP hTp hm hmb Φ v hXm hYm
      hXj hYj hvj hXs hvs hdx hdy hJx hJy hGX hGY sol hρs hβs hρj hβj hPres hWm hWp hw hCurv flow mass
      hInv hInvCap Kop B hKop hKv hB hBdr hPon hκm hMm hAv hAvmax hVel hNs hNm hNmP hNr hSrc hMat hRead
      (Cmat .massResidual) (hKmat .massResidual) (hKmatEq .massResidual) (inv_pos.mpr hP₀) hρLow
      hBmat (hKmatCap .massResidual) G₀ G₁ hTwo U₀ U₁ hU₀ hU₁ hU₀r hU₁r
  obtain ⟨Q,hQ,_,hDz⟩ := sol.exists_correctedMaterialEquation_same_velocity_closedRates hT
    (hX.mono hO) (fun t ht => hXs ⟨t,Ioo_subset_Icc_self ht⟩)
    (fun t ht => (hGY t ht).1) hYm hv hρ hρpos hγc (hMassC.mono hO) hODE hRate
    (fun y _ => Prod.ext rfl ((Φ y.1).symm_apply_apply y.2))
    (fun y _ => Prod.ext rfl ((Φ y.1).apply_symm_apply y.2)) hw hInv hCv hInvCap hPres
    (inv_pos.mpr hP₀) (fun y hy => hRangeSlab y (hO hy)) flow mass Kop B hKop hB hVel hW hΓ G₀ G₁ hTwo
  let μ := slabMassMeasure T ρ
  let A := operatorFieldOnL2 μ (hVel.toLp (velocityJacobian v))
  let Bvel := operatorFieldOnL2 μ (hW.toLp _)
  let Sγ : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  let D := operatorFieldOnL2 μ ((Sγ.comp_memLp' hΓ).toLp _)
  let z := sol.velocity-Q G₁
  let Hr := (A-D-D) z
  let Dz := Q (G₀-A.adjoint (G₁-Q G₁)-(A-Bvel) (z+Q G₁))+(Hr-Q Hr)
  change IsWeakMassMaterialDerivative ρ v z Dz at hDz
  obtain ⟨N,W,V,U,hN,hDb,hWsp,hW₀,hV₀,hAdd,hU,hUrep,hInitial,hUsize⟩ :=
    exists_fixed_Dz_and_velocityTrace_from_kinematicL2 hT (inv_pos.mpr hP₀) hP₀.le hCapρ hBv hBγ
      (show 4 ≤ b+2 by omega) (Nat.add_le_add_right hmb 2) hBmat Φ v c
      hX hY hYm hρc hMassC hYd (hc.of_le (by norm_num)) hMassInv hcm hCpos
      hv.continuousOn hDiv hγc hγ hODE hRate (fun y hy => hw y.1 hy.1 y.2)
      hPres hChange hRangeSlab hWord hvs hcs hρs Bg hBg hBg₀ hVcap hΓcap hA hAder hAt
      (fun t l hl hle => Eventually.of_forall (hAcap t l hl hle)) hVel hW hΓ Cmat hKmat hKmatEq hKmatCap
      Q hQ G₀ G₁ sol.velocity hDz U₀ Uv U₁ hU₀ hUv hU₁ hU₀r hUvr hU₁r hUvn
  exact ⟨N,Q,Dz,W,V,U,rate,disp,hN,hQ,hDz,hDb,hWsp,hW₀,hV₀,hAdd,hU,hUrep,hInitial,
    hDr,hDisp,hKinematicRep,hUsize,hRateBound,hDispBound⟩

end ChaplyginBlowup.Acoustic
