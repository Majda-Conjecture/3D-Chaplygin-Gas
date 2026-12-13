import ChaplyginBlowup.JacobiFiniteBeforeTraceFromPhysicalSourcesC1
import ChaplyginBlowup.JacobiDisplacementFlowVelocityClosedRates
import ChaplyginBlowup.FiniteFlowJacobianSlabWordsC1
import ChaplyginBlowup.WeightedInverseSameSolutionOutput

/-! Velocity, material rate and displacement immediately before supplement (3.74).
The very same Jacobi solution is used to construct the square-integrable
velocity, estimate Dz, take its flow trace, and recover the velocity. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational
set_option maxRecDepth 4500 in
set_option maxHeartbeats 32000000 in
theorem OrdinaryJacobiSolution.exists_finite_physical_kinematic_trace_via_same_Dz_closedRates
    (b a : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ,
    ∀ {T P aᵥ R : ℝ} (hT : 0 < T), 2 ≤ P → |aᵥ| ≤ 2 → 1 ≤ R →
    Real.sqrt T ≤ P^a → (Real.sqrt T)⁻¹ ≤ P^a → ∀ {m : ℕ}, b < m →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let Sclosed := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    ContDiffOn ℝ 1 X Sclosed → Measurable X → ContDiffOn ℝ 1 Y Sclosed → Measurable Y →
    ContDiffOn ℝ 2 v Sclosed → ClosedSlabFlowRegularity T X v →
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => Y (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) Sclosed) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => Y (z.1,x)) z.2) Sclosed) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) Sclosed) →
    let A := velocityJacobian v ∘ flowLift X
    (∀ l : List Space, l.length ≤ 1 → ∃ C : ℝ, ∀ z ∈ Sclosed,
      ‖orderedDerivative (spacetimeSpatialWord l) v z‖ ≤ C) →
    ∀ {βseed c : SpaceTime → ℝ},
    let β (y : SpaceTime) := ⟪v y,conjugatingLogGradient aᵥ R y.2⟫
    let ρ (y : SpaceTime) := (c y)⁻¹
    ∀ {G : MassSlabL2 T ρ} (J : OrdinaryJacobiSolution X v ρ βseed G),
    ContDiffOn ℝ 2 c Sclosed → Measurable c → (∀ y ∈ Sclosed, 0 < c y) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => ρ (z.1,x)) z.2) Sclosed) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => β (z.1,x)) z.2) Sclosed) →
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) → (∀ z ∈ Sclosed, 0 < lagrangianMass X ρ z) →
    let γ := relativeMassResidual ρ v
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) I (t:ℝ)) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    let H (j : ℕ) := weightedInverseBackgroundSobolevNorm j Bg Γ E
    (3:ℝ)^(b+3)*H (b+2) ≤ P^a →
    let Z (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))
    let Geom (Φ' : ℝ → Space ≃ₜ Space) (n : ℕ) (d J K L N : ℝ) :=
      ∀ t : I, let W (x : Space) := Φ' t x-x
      ContDiff ℝ ∞ (Φ' t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (Φ' t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Φ' t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (Φ' t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (Φ' t : Space → Space) x‖ ≤ L^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ N
    let GeomBounds (Φ' : ℝ → Space ≃ₜ Space) (d J K L N₀ N₁ : ℝ) :=
      0 < d ∧ 1 ≤ J ∧ 1 ≤ K ∧ 0 ≤ L ∧ 0 < N₀ ∧ 0 < N₁ ∧
      J ≤ 6*K^6 ∧ K ≤ P^a ∧ Real.sqrt (d⁻¹) ≤ P^a ∧ N₀ ≤ P^a ∧ N₁ ≤ Z a*H m ∧
      Geom Φ' b d J K L N₀ ∧ Geom Φ' m d J K L N₁
    ∀ {dₓ Jₓ Kₓ Lₓ X₀ X₁ dᵧ Jᵧ Kᵧ Lᵧ Y₀ Y₁ : ℝ},
    GeomBounds Φ dₓ Jₓ Kₓ Lₓ X₀ X₁ → GeomBounds (fun t => (Φ t).symm) dᵧ Jᵧ Kᵧ Lᵧ Y₀ Y₁ →
    let w (t : I) (x : Space) := lagrangianMass X ρ (t,x)
    (∀ t x, w t x ∈ Icc P⁻¹ P) →
    let F (t : I) (x : Space) := spatialOperatorEntries (velocityJacobian X (t,x)-1)
    let RawW (t : I) (n : ℕ) (N : ℝ) :=
      CoordinateL2Bound (F t) n N ∧ CoordinateL2Bound (fun x => w t x-1) n N
    ∀ {N₀ N₁ : ℝ}, 0 < N₀ → 0 < N₁ → N₀ ≤ P^a → N₁ ≤ Z a*H m →
    let Raw (t : I) (n : ℕ) (N : ℝ) :=
      RawW t n N ∧ CoordinateL2Bound (fun x => spatialOperatorEntries (A (t,x))) n N
    (∀ t, Raw t (b+2) N₀) → (∀ t, Raw t m N₁) →
    ∀ (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ),
    ∀ {r κ Cinv Cβ Jmax k : ℝ}, 0 ≤ r → 0 < κ → 0 < Cinv → 0 ≤ Cβ → 0 ≤ Jmax → 0 ≤ k →
    Cinv ≤ P^a → κ⁻¹ ≤ P^a → 1+r*Jmax ≤ P^a →
    1+T/Real.pi ≤ P^a →
    (∀ t ∈ I, ∀ x, IsUnit (velocityJacobian X (t,x))) →
    (∀ t ∈ I, ∀ x, ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ Cinv) →
    ∀ (K B : SlabEndomorphism T),
    ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) →
    (∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2) →
    ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖β (flowLift X (t,x)) • A (t,x)‖ ≤ Cβ) →
    (∀ z : Graph T SpatialL2, z ∈ H10 T → ‖J.massScaling z.fst‖ ≤ r*‖J.massScaling z.snd‖) →
    κ ≤ 1-k*r^2-‖B‖*r-Cβ*r^2 →
    let M := massScaledFlowJacobian X ρ
    let L (z : SpaceTime) := A z-(A z).adjoint+β (flowLift X z) • 1
    MemLp A ∞ (labelSlabMeasure T) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖A (t,x)‖ ≤ Jmax) →
    BoundedOperatorSpatialWords 0 Sclosed (halfResidualVelocityJacobian v γ ∘ flowLift X) →
    ∀ {D₀ D₁ : ℝ}, 0 ≤ D₀ → 0 ≤ D₁ → D₀ ≤ P^a → D₁ ≤ Z a*H m →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) (b+2) D₀) →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) m D₁) →
    ∀ (Gweight G₀ G₁ : MassSlabL2 T ρ), solvesJacobiLabel X v ρ β Gweight 0 J.displacement →
    (∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪G₁ y,materialDerivative v (φ : SpaceTime → Space) y+
        spatialDivergence v y • φ y⟫ ∂slabVolume T)+
      (∫ y, ⟪(Gweight-G₀ : MassSlabL2 T ρ) y,φ y⟫ ∂slabVolume T) = 0) →
    ∀ (U₀ : List Space → spaceFirstL2 T) (U₁ : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U₀ → (∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t)) →
    let slices := slabSpatialSlices T
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (U₀ []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (U₁ []) t x = G₁ (t,x)) →
    ∀ {fA : SpaceTime → ℝ} {JA : SpaceTime → Space} (Yac : AcousticDriveSolution T hT c v fA JA)
      (prev : PhysicalInverseSpatialReadout J Yac (m-1)) (src : List Space → TimeL2 T EnergySpace),
    let Fbase := weightedInverseSourceSobolevNorm src b
    let Ftop := weightedInverseSourceSobolevNorm src m+prev.sobolevSize (m-1)
    let rhs := Ftop+H m*Fbase
    ‖spatialSobolevTraceSize U₁ b‖ ≤ P^a*Fbase → ‖spatialSobolevTraceSize U₁ m‖ ≤ Z a*rhs →
    labelTimeSobolevNorm U₀ b+Real.sqrt T*‖spatialSobolevTraceSize U₁ b‖ ≤ P^a*Fbase →
    labelTimeSobolevNorm U₀ m+Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖ ≤ Z a*rhs →
    let rMass := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂τ
    let ell := Real.pi/T*Real.exp (-rMass/2)
    ∃ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (Dz : MassSlabL2 T ρ)
      (W Vq U : List Space → Trace T SpatialL2) (rate disp : List Space → spaceFirstL2 T),
      let z := J.velocity-Q G₁
      (∀ f, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) ∧
      IsSliceSolenoidalProjection ρ Q ∧ IsWeakMassMaterialDerivative ρ v z Dz ∧
      HasSlabSobolevBounds b m (N Dz) (P^d*Fbase) (Z d*rhs) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧ traceToLp hT.le (W []) = N z ∧
      traceToLp hT.le (Vq []) = N (Q G₁) ∧ (∀ l, U l = W l+Vq l) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = J.velocity (t,x)) ∧
      (U₁ [] (leftEndpoint hT.le) = 0 → U [] (leftEndpoint hT.le) = W [] (leftEndpoint hT.le)) ∧
      HasSpatialWeakDerivativesTo m rate ∧ HasSpatialWeakDerivativesTo m disp ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (rate []) t x =
        J.kinematics.Dξ (t,x)-γ (t,x) • J.kinematics.ξ (t,x) ∧ slices.symm (disp []) t x = J.kinematics.ξ (t,x)) ∧
      ‖spatialSobolevTraceSize U m‖+labelTimeSobolevNorm rate m+ell*labelTimeSobolevNorm disp m ≤ Z d*rhs := by
  obtain ⟨s,hBefore⟩ := OrdinaryJacobiSolution.exists_finite_preTrace_L2_of_actual_doubleSourceC1 b a hb
  let a₁ := max s a
  obtain ⟨dTrace,hTrace⟩ := exists_displacement_velocityTrace_via_corrected_material_closedRates b a a₁ hb
  let d := max s dTrace+1
  refine ⟨d,?_⟩
  intro T P aᵥ R hT hP haw hR ht hti m hbm Φ v I τ Sclosed X Y
    hX hXmeas hY hYmeas hv hFlow hXs hYs hvs hXjets hYjets hvjets A hVwords βseed c β ρ G J
    hc hcm hcpos hcSlice hρjets hβjets hcRan hw γ hγSlice hMassRate Bg Γ E hBg hΓ hBgRep hΓRep H hHlow Z Geom GeomBounds
    dₓ Jₓ Kₓ Lₓ X₀ X₁ dᵧ Jᵧ Kᵧ Lᵧ Y₀ Y₁ hXGeom hYGeom w hRange F RawW
    N₀ N₁ hN₀ hN₁ hN₀P hN₁P Raw hRaw₀ hRaw₁ flow mass
    r κ Cinv Cβ Jmax k hr hκ hCinv hCβ hJmax hk hCinvP hκP hJmaxP hTπ hIsUnit hJacInv
    K B hK hKquad hB hβA hPoincare hκBound M L hA hAmax hRwords
    D₀ D₁ hD₀ hD₁ hD₀P hD₁P hDrift₀ hDrift₁ Gweight G₀ G₁ hWeighted hMaterial
    U₀ U₁ hU₀ hU₁ slices hU₀rep hU₁rep fA JA Yac prev src Fbase Ftop rhs hTrace₀ hTrace₁ hSource₀ hSource₁ rMass ell
  have hP₀ := zero_lt_two.trans_le hP
  have hP₁ := one_le_two.trans hP
  have hR₀ := zero_lt_one.trans_le hR
  let O := slabInterior T
  have hInt : (O : Set SpaceTime) ⊆ Sclosed := fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hρ : ContDiffOn ℝ 2 ρ Sclosed := hc.inv fun z hz => (hcpos z hz).ne'
  have hρpos (z : SpaceTime) (hz : z ∈ Sclosed) : 0 < ρ z := inv_pos.mpr (hcpos z hz)
  have hρRan (z : SpaceTime) (hz : z ∈ Sclosed) : P⁻¹ ≤ ρ z ∧ ρ z ≤ P := by
    have hc₀ := hcpos z hz
    have hy := hcRan ⟨z.1,hz.1⟩ z.2
    exact ⟨(inv_le_inv₀ hP₀ hc₀).mpr hy.2,by
      simpa only [ρ,inv_inv] using (inv_le_inv₀ hc₀ (inv_pos.mpr hP₀)).mpr hy.1⟩
  have hβSlice (t : I) : ContDiff ℝ ∞ (fun x => β (t,x)) :=
    (hvs t).inner ℝ (conjugatingLogGradient_contDiff aᵥ hR₀)
  have hρSlice (t : I) : ContDiff ℝ ∞ (fun x => ρ (t,x)) :=
    (hcSlice t).inv fun x => (hcpos (t,x) ⟨t.property,mem_univ x⟩).ne'
  have hJac := contDiffOn_one_of_spatialJet_zero (velocityJacobian_spatialJet_contDiffOn_one hXjets 0)
  have hVWords := orderedSpatialWords_of_sliceJets
    (fun t ht => hvs ⟨t,Ioo_subset_Icc_self ht⟩) (fun k => (hvjets k).mono hInt)
  have hFbase := weightedInverseSourceSobolevNorm_nonneg src b
  have hFtop : 0 ≤ Ftop := add_nonneg (weightedInverseSourceSobolevNorm_nonneg src m)
    (weightedInversePhysicalSobolevNorm_nonneg hT.le (m-1) prev.velocity prev.acoustic prev.rate prev.displacement)
  have hBackground : 0 ≤ H m := by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity
  have hRhs : 0 ≤ rhs := add_nonneg hFtop (mul_nonneg hBackground hFbase)
  obtain ⟨hEq,hJ,hγ,Vslab,rate,disp,hVslab,hRate,hDisp,hVrep,hKin,hVl,hVh,hSum⟩ :=
    hBefore hT hP hbm Φ v hX hXmeas hY hYmeas hv hvs
      (fun k => (hXjets k).mono hInt) (fun k => (hYjets k).mono hInt) (fun k => (hvjets k).mono hInt)
      hFlow.path_rate hVwords J hρ hcm.inv hρSlice hβSlice
      (fun k => (hρjets k).mono hInt) (fun k => (hβjets k).mono hInt) hcSlice hρpos hw
      hγSlice hMassRate Bg Γ E hBg hΓ hBgRep hΓRep
      hHlow hXGeom hYGeom hRange hN₀ hN₁ hN₀P hN₁P hRaw₀ hRaw₁ flow mass hρRan
      hr hκ hCinv hCβ hJmax hk hCinvP hκP hJmaxP hTπ hIsUnit hJacInv K B hK hKquad hB hβA
      hPoincare hκBound hA hAmax hRwords hD₀ hD₁ hD₀P hD₁P hDrift₀ hDrift₁
      Gweight G₀ G₁ hWeighted hMaterial U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep hFbase hFtop hSource₀ hSource₁
  have hθ : 0 ≤ ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  have hLo {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP₁ h
  have hHi {i j : ℕ} (h : i ≤ j) : Z i ≤ Z j :=
    mul_le_mul (hLo (Nat.mul_le_mul_right _ h))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hθ))
      (Real.exp_pos _).le (pow_nonneg hP₀.le _)
  have hβμ : MemLp (fun z => β z • (1:Space →L[ℝ] Space)) ⊤ (slabMassMeasure T ρ) := by
    let O' := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    have hSm : MeasurableSet O' := measurableSet_Ioo.prod MeasurableSet.univ
    have hSub : O' ⊆ Sclosed := fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    have hAc : slabMassMeasure T ρ ≪ slabVolume T := withDensity_absolutelyContinuous _ _
    have hCont := (contDiffOn_one_of_spatialJet_zero (hβjets 0)).smul
      (contDiffOn_const (c := (1 : Space →L[ℝ] Space)))
    obtain ⟨M₀,hM₀⟩ := hVwords [] (Nat.zero_le _)
    apply memLp_top_of_bound (((hCont.continuousOn.mono hSub).aemeasurable hSm).aestronglyMeasurable.mono_ac hAc)
      (max 0 M₀*(|aᵥ|/(2*R)))
    apply hAc.ae_le ((ae_restrict_mem hSm).mono ?_)
    intro z hz
    have hVel : ‖v z‖ ≤ max 0 M₀ := (hM₀ z (hSub hz)).trans (le_max_right _ _)
    have hProd := (abs_real_inner_le_norm (v z) (conjugatingLogGradient aᵥ R z.2)).trans
      (mul_le_mul hVel (conjugatingWeight_log_gradient_bounds aᵥ hR₀ z.2).1 (norm_nonneg _) (le_max_left _ _))
    change ‖β z • (1 : Space →L[ℝ] Space)‖ ≤ max 0 M₀*(|aᵥ|/(2*R))
    simpa only [β,norm_smul,Real.norm_eq_abs,show ‖(1:Space →L[ℝ] Space)‖ = 1 from ContinuousLinearMap.norm_id,mul_one] using hProd
  have hLow : (3:ℝ)^(b+2)*H (b+2) ≤ P^a := calc
    _ ≤ (3:ℝ)^(b+3)*H (b+2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity)
    _ ≤ _ := hHlow
  have hU₀l := (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg (spatialSobolevTraceSize U₁ b)))).trans hSource₀
  have hU₀h := (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg (spatialSobolevTraceSize U₁ m)))).trans hSource₁
  have ha : a ≤ a₁ := le_max_right _ _
  have hs : s ≤ a₁ := le_max_left _ _
  obtain ⟨N,Q,Dz,W,Vq,U,hN,hQ,hDz,hDB,hW,hU,hWrep,hQrep,hAdd,hUrep,hUae,hInit,hUcost⟩ :=
    hTrace hT hP haw hR (ht.trans (hLo ha)) (hti.trans (hLo ha)) m hbm.le Φ v c
      hX hXmeas hY hYmeas hv hc hcm hFlow hJac hXs hYs hvs hcSlice hγSlice hVWords hMassRate hcpos hw
      hCinv hJacInv hcRan Bg Γ E hBg hΓ hBgRep hΓRep hLow flow mass K B hK hB hJ hβμ hγ
      G₀ G₁ G J hEq U₀ Vslab U₁ hU₀ hVslab hU₁ hU₀rep hVrep hU₁rep
      src prev.velocity prev.acoustic prev.rate prev.displacement
      (hU₀l.trans (mul_le_mul_of_nonneg_right (hLo ha) hFbase)) (hU₀h.trans (mul_le_mul_of_nonneg_right (hHi ha) hRhs))
      (hVl.trans (mul_le_mul_of_nonneg_right (hLo hs) hFbase)) (hVh.trans (mul_le_mul_of_nonneg_right (hHi hs) hRhs))
      (hTrace₀.trans (mul_le_mul_of_nonneg_right (hLo ha) hFbase)) (hTrace₁.trans (mul_le_mul_of_nonneg_right (hHi ha) hRhs))
  have hTr (f : Trace T SpatialL2) : ∀ᵐ t ∂τ, traceToLp hT.le f t = traceExtension hT.le f t :=
    traceToLp_ae hT.le f
  have hMassU : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = J.velocity (t,x) := by
    filter_upwards [hTr (U []),hUae] with t ht' he
    rw [ht']; exact he
  let e := max s dTrace
  have hu' : ‖spatialSobolevTraceSize U m‖ ≤ Z e*rhs :=
    hUcost.trans (mul_le_mul_of_nonneg_right (hHi (le_max_right _ _)) hRhs)
  have hKin' : labelTimeSobolevNorm rate m+ell*labelTimeSobolevNorm disp m ≤ Z e*rhs :=
    (by linarith only [hSum,labelTimeSobolevNorm_nonneg Vslab m] : _ ≤ Z s*rhs).trans
      (mul_le_mul_of_nonneg_right (hHi (le_max_left _ _)) hRhs)
  have hZ : 2 ≤ P^(m+1)*Real.exp (((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)) := hP.trans (calc
    _ ≤ P^(m+1) := by simpa only [pow_one] using hLo (show 1 ≤ m+1 by omega)
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg hP₀.le _) (Real.one_le_exp hθ))
  have hAddCost : 2*(Z e*rhs) ≤ Z d*rhs := calc
    _ ≤ (P^(m+1)*Real.exp (((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*(Z e*rhs) :=
      mul_le_mul_of_nonneg_right hZ (mul_nonneg (by dsimp only [Z]; positivity) hRhs)
    _ = _ := by
      change _ = P^((e+1)*(m+1))*Real.exp (((e+1:ℕ):ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*rhs
      rw [Nat.add_mul,Nat.one_mul,pow_add,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
      dsimp only [Z]; ring
  have hd : dTrace ≤ d := le_trans (le_max_right _ _) (Nat.le_succ _)
  refine ⟨N,Q,Dz,W,Vq,U,rate,disp,hN,hQ,hDz,hDB.mono (mul_le_mul_of_nonneg_right (hLo hd) hFbase)
    (mul_le_mul_of_nonneg_right (hHi hd) hRhs),hW,hWrep,hQrep,hAdd,hU,hMassU,hInit,hRate,hDisp,hKin,?_⟩
  exact (by linarith only [hu',hKin'] : _ ≤ 2*(Z e*rhs)).trans hAddCost

end ChaplyginBlowup.Acoustic
