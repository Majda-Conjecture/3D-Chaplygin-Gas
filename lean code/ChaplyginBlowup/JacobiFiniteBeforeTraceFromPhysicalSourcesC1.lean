import ChaplyginBlowup.WeightedJacobiLabelClosedRates
import ChaplyginBlowup.ClosedSlabFlowChangeOfVariables
import ChaplyginBlowup.JacobiClosedCoercivity
import ChaplyginBlowup.JacobiRadialForcing
import ChaplyginBlowup.NormalisedSlabEquivalence
import ChaplyginBlowup.PiolaFiniteMassPowerOrderBound
import ChaplyginBlowup.PiolaFinitePhysicalForcingFixedL2C1
import ChaplyginBlowup.JacobiFiniteDisplacementKinematicsBeforeTraceC1

/-! The L² estimates before the time trace. Starting from the original
Jacobi displacement and G₀,G₁, construct the fixed-coordinate derivative,
its primitive, and the physical velocity, displacement and material rate.
The weak two-source equation is retained for estimating Dz afterwards. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational
set_option maxRecDepth 4500 in
set_option maxHeartbeats 32000000 in
theorem OrdinaryJacobiSolution.exists_finite_preTrace_L2_of_actual_doubleSourceC1
    (b a : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ,
    ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {m : ℕ}, b < m →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let Sclosed := I ×ˢ (univ : Set Space)
    let S := slabInterior T
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    ContDiffOn ℝ 1 X Sclosed → Measurable X → ContDiffOn ℝ 1 Y Sclosed → Measurable Y →
    ContDiffOn ℝ 2 v Sclosed →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) S) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => Y (z.1,x)) z.2) S) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) S) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (flowLift X (t,x))) I (t:ℝ)) →
    let A := velocityJacobian v ∘ flowLift X
    (∀ l : List Space, l.length ≤ 1 → ∃ C : ℝ, ∀ z ∈ Sclosed,
      ‖orderedDerivative (spacetimeSpatialWord l) v z‖ ≤ C) →
    ∀ {β βseed c : SpaceTime → ℝ},
    let ρ (y : SpaceTime) := (c y)⁻¹
    ∀ {G : MassSlabL2 T ρ} (J : OrdinaryJacobiSolution X v ρ βseed G),
    ContDiffOn ℝ 2 ρ Sclosed → Measurable ρ →
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => β (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => ρ (z.1,x)) z.2) S) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => β (z.1,x)) z.2) S) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ y ∈ Sclosed, 0 < ρ y) → (∀ z ∈ Sclosed, 0 < lagrangianMass X ρ z) →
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
    ∀ {ρmax : ℝ}, (∀ z ∈ Sclosed, P⁻¹ ≤ ρ z ∧ ρ z ≤ ρmax) →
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
    ∀ {Fbase Ftop : ℝ}, 0 ≤ Fbase → 0 ≤ Ftop →
    let rhs := Ftop+H m*Fbase
    labelTimeSobolevNorm U₀ b+Real.sqrt T*‖spatialSobolevTraceSize U₁ b‖ ≤ P^a*Fbase →
    labelTimeSobolevNorm U₀ m+Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖ ≤ Z a*rhs →
    let rMass := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂τ
    solvesJacobiLabel X v ρ β G₀ G₁ J.displacement ∧
    MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ) ∧ MemLp γ ⊤ (slabMassMeasure T ρ) ∧
    ∃ U rate displacement : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m U ∧ HasSpatialWeakDerivativesTo m rate ∧ HasSpatialWeakDerivativesTo m displacement ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (U []) t x = J.velocity (t,x)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
        slices.symm (rate []) t x = J.kinematics.Dξ (t,x)-γ (t,x) • J.kinematics.ξ (t,x) ∧
        slices.symm (displacement []) t x = J.kinematics.ξ (t,x)) ∧
      labelTimeSobolevNorm U b ≤ P^d*Fbase ∧ labelTimeSobolevNorm U m ≤ Z d*rhs ∧
      labelTimeSobolevNorm U m+labelTimeSobolevNorm rate m+
        (Real.pi/T*Real.exp (-rMass/2))*labelTimeSobolevNorm displacement m ≤ Z d*rhs := by
  let θ (j : ℕ) := ((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)
  have hθ (j : ℕ) (hj : b ≤ j) : ((j:ℝ)+1)^3 ≤ θ j := by
    have hJ : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hThree : (3:ℝ) ≤ (j:ℝ)+2 := by linarith only [hJ]
    exact le_mul_of_one_le_right (by positivity) ((Real.le_log_iff_exp_le (by linarith only [hThree])).mpr
      (Real.exp_one_lt_three.le.trans hThree))
  obtain ⟨dMass,hMassPower⟩ := exists_finite_flowMassPower_coordinateBounds b a (by omega) 1 θ hθ
  let aFix := a+dMass+1
  obtain ⟨d₀,d₁,hFixed⟩ := OrdinaryJacobiSolution.exists_finite_piolaDerivative_from_physicalSobolev_cubicLog_of_C1 b aFix (by omega)
  let e := aFix+d₀+d₁
  obtain ⟨d,hPhysical⟩ := OrdinaryJacobiSolution.exists_finite_kinematicL2_before_corrected_trace_of_C1 b e hb
  refine ⟨d,?_⟩
  intro T P hT hP m hbm Φ v I τ Sclosed S X Y
    hX hXmeas hY hYmeas hv hvs hXjets hYjets hvjets hODE A hVwords β βseed c ρ G J
    hρ hρmeas hρs hβs hρjets hβjets hc hρpos hw
    γ hγSlice hMassRate Bg Γ E hBg hΓ hBgRep hΓRep H hHlow Z Geom GeomBounds
    dₓ Jₓ Kₓ Lₓ X₀ X₁ dᵧ Jᵧ Kᵧ Lᵧ Y₀ Y₁ hXGeom hYGeom w hRange F RawW
    N₀ N₁ hN₀ hN₁ hN₀P hN₁P Raw hRaw₀ hRaw₁ flow mass ρmax hρRange
    r κ Cinv Cβ Jmax k hr hκ hCinv hCβ hJmax hk hCinvP hκP hJmaxP hTπ hIsUnit hJacInv
    K B hK hKquad hB hβA hPoincare hκBound M L hA hAmax hRwords
    D₀ D₁ hD₀ hD₁ hD₀P hD₁P hDrift₀ hDrift₁ Gweight G₀ G₁ hWeighted hMaterial
    U₀ U₁ hU₀ hU₁
    slices hU₀rep hU₁rep Fbase Ftop hFbase hFtop rhs hSource₀ hSource₁ rMass
  obtain ⟨hdₓ,hJₓ,hKₓ,hLₓ,hX₀,hX₁,hJₓK,hKₓP,hdₓP,hX₀P,hX₁P,hXGeom₀,hXGeom₁⟩ := hXGeom
  obtain ⟨hdᵧ,hJᵧ,hKᵧ,hLᵧ,hY₀,hY₁,hJᵧK,hKᵧP,hdᵧP,hY₀P,hY₁P,hYGeom₀,hYGeom₁⟩ := hYGeom
  have hSm : MeasurableSet (S : Set SpaceTime) := S.isOpen.measurableSet
  have hClosed : (S : Set SpaceTime) ⊆ Sclosed := fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hSae : ∀ᵐ z ∂slabVolume T, z ∈ S := ae_restrict_mem hSm
  have hDet (z : SpaceTime) (hz : z ∈ S) :
      0 ≤ (Piola.jacobian (fun x => X (z.1,x)) z.2).det := by
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    exact (hdₓ.le.trans ((hXGeom₁ t).2.1 z.2)).trans_eq
      (spatial_fderiv_det_eq_piola ((hXGeom₁ t).1.differentiable (by simp) z.2))
  have hXd (z : SpaceTime) (hz : z ∈ S) : DifferentiableAt ℝ X z :=
    (((hX.mono hClosed).contDiffAt (S.isOpen.mem_nhds hz))).differentiableAt one_ne_zero
  have hYd (z : SpaceTime) (hz : z ∈ S) : DifferentiableAt ℝ Y z :=
    (((hY.mono hClosed).contDiffAt (S.isOpen.mem_nhds hz))).differentiableAt one_ne_zero
  have hPres := measurePreserving_flowLift_mass_of_differentiable hXd hXmeas
    (fun t _ => (Φ t).bijective) hDet hρmeas (fun z hz => (hρpos z (hClosed hz)).le)
  have hXs (t : I) : ContDiff ℝ ∞ (fun x => X (t,x)) := (hXGeom₁ t).1
  obtain ⟨hwSlice,hwJet⟩ := lagrangianMass_spatialSliceJets_of_C1 hXs hρs hXjets hρjets
  have hwCont := contDiffOn_one_of_spatialJet_zero (hwJet 0)
  have hMassMeas : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    hwCont.continuousOn.aemeasurable hSm
  have hMassPos : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    hSae.mono fun z hz => hw z (hClosed hz)
  have hInvLeft (z : SpaceTime) (_ : z ∈ S) : flowLift Y (flowLift X z) = z :=
    Prod.ext rfl ((Φ z.1).symm_apply_apply z.2)
  have hInvRight (z : SpaceTime) (_ : z ∈ S) : flowLift X (flowLift Y z) = z :=
    Prod.ext rfl ((Φ z.1).apply_symm_apply z.2)
  obtain ⟨lift,hLift⟩ := exists_normalisedSlabL2Equiv hPres hYmeas hInvLeft hMassMeas hMassPos
  have hVmeas : AEMeasurable (velocityJacobian v) (slabVolume T) :=
    (contDiffOn_one_of_spatialJet_zero (velocityJacobian_spatialJet_contDiffOn_one hvjets 0)).continuousOn.aemeasurable hSm
  choose C hC using fun i : Fin 3 => hVwords [axis i] (by simp)
  have hDv (z : SpaceTime) (hz : z ∈ S) : ‖velocityJacobian v z‖ ≤ ∑ i : Fin 3, C i := by
    refine (opNorm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hd := ((hv.mono hClosed).contDiffAt (S.isOpen.mem_nhds hz)).differentiableAt (by norm_num)
    rw [velocityJacobian_apply hd]
    exact hC i z (hClosed hz)
  have hAbs := withDensity_absolutelyContinuous (slabVolume T) (ENNReal.ofReal ∘ ρ)
  have hVelMem : MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ) :=
    memLp_top_of_bound (hVmeas.aestronglyMeasurable.mono_ac hAbs) _ (hAbs.ae_le (hSae.mono hDv))
  have hρne (z : SpaceTime) (hz : z ∈ S) : ρ z ≠ 0 := (hρpos z (hClosed hz)).ne'
  have hγ : ContDiffOn ℝ 1 γ S :=
    relativeMassResidual_contDiffOn_one S.isOpen (hv.mono hClosed) (hρ.mono hClosed) hρne
  have hγMeas : AEMeasurable γ (slabVolume T) := hγ.continuousOn.aemeasurable hSm
  obtain ⟨Khalf,hKhalf⟩ := hRwords [] (by simp)
  have hγBound (z : SpaceTime) (hz : z ∈ S) : ‖γ z‖ ≤ 2*((∑ i : Fin 3, C i)+Khalf) := by
    have hLabel := hKhalf (flowLift Y z) ⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩
    change ‖halfResidualVelocityJacobian v γ (flowLift X (flowLift Y z))‖ ≤ Khalf at hLabel
    rw [hInvRight z hz] at hLabel
    have hNorm := (norm_sub_le (velocityJacobian v z) (halfResidualVelocityJacobian v γ z)).trans
      (add_le_add (hDv z hz) hLabel)
    rw [halfResidualVelocityJacobian,sub_sub_cancel] at hNorm
    change ‖(γ z/2) • ContinuousLinearMap.id ℝ Space‖ ≤ (∑ i : Fin 3, C i)+Khalf at hNorm
    rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,norm_div,show ‖(2:ℝ)‖ = 2 by norm_num] at hNorm
    exact ((div_le_iff₀ (show (0:ℝ) < 2 by norm_num)).mp hNorm).trans_eq (mul_comm _ _)
  have hγMem : MemLp γ ⊤ (slabMassMeasure T ρ) :=
    memLp_top_of_bound (hγMeas.aestronglyMeasurable.mono_ac hAbs) _ (hAbs.ae_le (hSae.mono hγBound))
  obtain ⟨Mmass,hMmass⟩ := exists_timeOperator_action mass.normalise mass.normalise_continuous
  obtain ⟨Mγ,hMγ⟩ := exists_timeOperator_action mass.halfResidual mass.halfResidual_continuous
  have hwInt (z : SpaceTime) (hz : z ∈ S) : 0 < lagrangianMass X ρ z := hw z (hClosed hz)
  have hρ₁ : ContDiffOn ℝ 1 ρ S := (hρ.mono hClosed).of_le (by norm_num)
  have hvInt := hv.mono hClosed
  have hDiv := spatialDivergence_contDiffOn_one S.isOpen hvInt
  have hInvMass := (hwCont.sqrt (fun z hz => (hwInt z hz).ne')).inv
    (fun z hz => (Real.sqrt_pos.2 (hwInt z hz)).ne')
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  obtain ⟨hEq,_⟩ := solvesJacobiLabel_of_acoustic_materialAdjoint_closedRates hT
    (hX.continuousOn.mono hClosed) (hY.mono hClosed) hvInt.continuousOn hDiv.continuousOn hρ₁
    hγ.continuousOn hwCont.continuousOn hInvMass hODE hMassRate hInvLeft hInvRight hwInt hPres
    (inv_pos.mpr hPpos) (fun z hz => hρRange z (hClosed hz)) hγMem
    mass Mmass Mγ hMmass hMγ lift hLift hWeighted hMaterial
  have hH : 1 ≤ H m := by
    dsimp only [H,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize Bg (m+2)),
      norm_nonneg (spatialSobolevTraceSize Γ (m+1)),norm_nonneg (spatialSobolevTraceSize E m)]
  have hInvSmooth (t : ℝ) (ht : t ∈ I) :
      ContDiff ℝ ∞ ((Φ t).symm : Space → Space) ∧
        ∀ x, 0 < (fderiv ℝ ((Φ t).symm : Space → Space) x).det :=
    ⟨(hYGeom₁ ⟨t,ht⟩).1,fun x => hdᵧ.trans_le ((hYGeom₁ ⟨t,ht⟩).2.1 x)⟩
  have hH₀ : 0 ≤ H m := zero_le_one.trans hH
  obtain ⟨C₀,C₁,hC₀,hC₁,hC₀P,hC₁P,hMass₀,hMass₁⟩ :=
    hMassPower hP hbm.le X ρ (fun t => (hXGeom₁ t).1) hwSlice hRange hN₀ hN₁ hH₀
      hN₀P hN₁P (fun t => (hRaw₀ t).1) (fun t => (hRaw₁ t).1) (-(1/2):ℝ) (by norm_num)
  have hMform (t : I) : (fun x => spatialOperatorEntries
      ((w t x)^(-(1/2):ℝ) • velocityJacobian X (t,x)-1)) =
      fun x => spatialOperatorEntries (M (t,x)-1) := by
    funext x
    have hwp : 0 ≤ w t x := (hw (t,x) ⟨t.property,mem_univ x⟩).le
    change spatialOperatorEntries ((w t x)^(-(1/2):ℝ) • velocityJacobian X (t,x)-1) =
      spatialOperatorEntries ((Real.sqrt (w t x))⁻¹ • velocityJacobian X (t,x)-1)
    rw [Real.rpow_neg hwp,← Real.sqrt_eq_rpow]
  have hJc := contDiffOn_one_of_spatialJet_zero (velocityJacobian_spatialJet_contDiffOn_one hXjets 0)
  have hMcont : ContDiffOn ℝ 1 M S := hInvMass.smul hJc
  have hpM : AEMeasurable M (slabVolume T) := hMcont.continuousOn.aemeasurable hSm
  have hpM' : AEMeasurable M (labelSlabMeasure T) := by
    simpa only [slabVolume_eq_prod,labelSlabMeasure] using hpM
  have hPoint (z : SpaceTime) (hz : z ∈ S) :
      ‖M z‖ ≤ (Real.sqrt (P⁻¹))⁻¹*Kₓ := by
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    change ‖(Real.sqrt (w t z.2))⁻¹ • velocityJacobian X z‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hW : 0 < Real.sqrt (P⁻¹) := Real.sqrt_pos.2 (inv_pos.mpr hPpos)
    have hQ : Real.sqrt (P⁻¹) ≤ Real.sqrt (w t z.2) := Real.sqrt_le_sqrt (hRange t z.2).1
    exact mul_le_mul ((inv_le_inv₀ (hW.trans_le hQ) hW).2 hQ)
      ((hXGeom₁ t).2.2.2.1 z.2).1 (norm_nonneg _) (inv_nonneg.mpr hW.le)
  have hM : MemLp M ∞ (labelSlabMeasure T) := by
    apply memLp_top_of_bound hpM'.aestronglyMeasurable ((Real.sqrt (P⁻¹))⁻¹*Kₓ)
    simpa only [slabVolume_eq_prod,labelSlabMeasure] using (hSae.mono hPoint)
  have hCurv : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      let z := flowLift X (t,x)
      jacobiCurvature ρ v z = γ z • velocityJacobian v z -
        (materialDerivative v (velocityJacobian v) z+velocityJacobian v z*velocityJacobian v z) := by
    filter_upwards [ae_timeInterior T] with t ht
    exact Eventually.of_forall fun x => jacobiCurvature_eq_materialDerivative_of_two S.isOpen
      (hρ.mono hClosed) hvInt hρne (show flowLift X (t,x) ∈ S from ⟨ht,mem_univ _⟩)
  have hwAll (t : ℝ) (ht : t ∈ I) (x : Space) : 0 < lagrangianMass X ρ (t,x) := hw (t,x) ⟨ht,mem_univ _⟩
  have hθm : 0 ≤ ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hPmono : Monotone (fun j : ℕ => P^j) := fun _ _ h => pow_le_pow_right₀ (one_le_two.trans hP) h
  have hZmono : Monotone Z := by
    intro i j hij
    dsimp only [Z]
    exact mul_le_mul (hPmono (Nat.mul_le_mul_right (m+1) hij))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hθm))
      (Real.exp_pos _).le (by positivity)
  have haFix : a ≤ aFix := by dsimp only [aFix]; omega
  have hPFix := hPmono haFix
  have hZFix := mul_le_mul_of_nonneg_right (hZmono haFix) hH₀
  let aMatrix := a+dMass
  let z := P^(m+1)*Real.exp (((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))
  have hZpow (k : ℕ) : z^k = Z k := by
    dsimp only [z,Z]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (m+1) k]
  have hz : 2 ≤ z := calc
    _ ≤ P := hP
    _ ≤ P^(m+1) := by simpa only [pow_one] using hPmono (Nat.succ_le_succ (Nat.zero_le m))
    _ ≤ z := le_mul_of_one_le_right (pow_nonneg hP₀ _) (Real.one_le_exp hθm)
  let M₀ := C₀+D₀
  let M₁ := C₁+D₁
  have hM₀P : M₀ ≤ P^aFix := calc
    _ ≤ P^aMatrix+P^aMatrix := add_le_add
      ((by linarith only [hC₀P] : C₀ ≤ P^dMass).trans (hPmono (Nat.le_add_left _ _)))
      (hD₀P.trans (hPmono (Nat.le_add_right _ _)))
    _ = 2*(P^aMatrix) := by ring
    _ ≤ P*(P^aMatrix) := mul_le_mul_of_nonneg_right hP (pow_nonneg hP₀ _)
    _ = _ := (pow_succ' P aMatrix).symm
  have hM₁P : M₁ ≤ Z aFix*H m := calc
    _ ≤ Z aMatrix*H m+Z aMatrix*H m := add_le_add
      (hC₁P.trans (mul_le_mul_of_nonneg_right (hZmono (Nat.le_add_left _ _)) hH₀))
      (hD₁P.trans (mul_le_mul_of_nonneg_right (hZmono (Nat.le_add_right _ _)) hH₀))
    _ = 2*(z^aMatrix*H m) := by rw [hZpow]; ring
    _ ≤ z*(z^aMatrix*H m) := mul_le_mul_of_nonneg_right hz
      (mul_nonneg (pow_nonneg (zero_le_two.trans hz) _) hH₀)
    _ = (z*z^aMatrix)*H m := (mul_assoc z (z^aMatrix) (H m)).symm
    _ = _ := congrArg (fun v : ℝ => v*H m) ((pow_succ' z aMatrix).symm.trans (hZpow aFix))
  have hPiola {n : ℕ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
      (h₁ : ∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) n c)
      (h₂ : ∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) n d) (t : I) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) n (c+d) ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) n (c+d) :=
    ⟨fun l hl => ⟨(h₁ t l hl).1,(h₁ t l hl).2.trans (le_add_of_nonneg_right hd)⟩,
     fun l hl => ⟨(h₂ t l hl).1,(h₂ t l hl).2.trans (le_add_of_nonneg_left hc)⟩⟩
  have hPiola₀ := hPiola hC₀.le hD₀ (fun t => by rw [← hMform t]; exact hMass₀ t) hDrift₀
  have hPiola₁ := hPiola hC₁ hD₁ (fun t => by rw [← hMform t]; exact hMass₁ t) hDrift₁
  have hRhs : 0 ≤ rhs := add_nonneg hFtop (mul_nonneg hH₀ hFbase)
  have hGrow₀ := mul_le_mul_of_nonneg_right hPFix hFbase
  have hGrow₁ := mul_le_mul_of_nonneg_right (hZmono haFix) hRhs
  obtain ⟨N,Jv,p,hN,hJv,hLower,hp,hSub,hIdentity,hLabelLo,hLabelHi⟩ :=
    hFixed hT hP hbm Φ v hXjets hXmeas hvjets hvs hInvSmooth
      hdₓ hJₓ hKₓ hX₀ hX₁ hLₓ hH hJₓK (hKₓP.trans hPFix) (hdₓP.trans hPFix)
      (hX₀P.trans hPFix) (hX₁P.trans hZFix) hXGeom₀ hXGeom₁
      hN₀ hN₁.le (hN₀P.trans hPFix) (hN₁P.trans hZFix) (fun t => ⟨(hRaw₀ t).1.1,(hRaw₀ t).2⟩)
      (fun t => ⟨(hRaw₁ t).1.1,(hRaw₁ t).2⟩) J hρs hβs hρjets hβjets hwAll hCurv flow mass
      hr hκ hCinv hCβ hJmax hk (hCinvP.trans hPFix) (hκP.trans hPFix) (hJmaxP.trans hPFix)
      (hTπ.trans hPFix) hIsUnit hJacInv
      K B hK hKquad hB hβA hPoincare hκBound hM hA hAmax
      (add_pos_of_pos_of_nonneg hC₀ hD₀) (add_nonneg hC₁ hD₁) hM₀P hM₁P hPiola₀ hPiola₁
      lift hLift G₀ G₁ hEq U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep hFbase hFtop
      (hSource₀.trans hGrow₀) (hSource₁.trans hGrow₁)
  let Read (y : SpaceTime) := (lagrangianMass X ρ y)⁻¹ • velocityJacobian X y
  obtain ⟨_,_,_,_,hReadSlices,_,_,hReadWords⟩ :=
    piolaFixedCoefficient_spatialWords_of_C1 hXs hvs hρs hβs hXjets hvjets hρjets hβjets hwAll
  obtain ⟨A₀,A₁,hA₀,hA₁,hCost₀,hCost₁,hLowRead,hHighRead⟩ :=
    hMassPower hP hbm.le X ρ (fun t => (hXGeom₁ t).1) hwSlice hRange hN₀ hN₁ hH₀
      hN₀P hN₁P (fun t => (hRaw₀ t).1) (fun t => (hRaw₁ t).1) (-1) (by norm_num)
  have hReadMem : MemLp Read ∞ (labelSlabMeasure T) :=
    memLp_top_operator_of_low_coordinateL2_of_spatialSlices
      (fun t ht => hReadSlices ⟨t,Ioo_subset_Icc_self ht⟩) hReadWords 1 hA₀.le
      ((ae_timeInterior T).mono fun t ht l hl => by
        let q : I := ⟨t,Ioo_subset_Icc_self ht⟩
        simpa only [Read,w,Real.rpow_neg_one] using hLowRead q l (show l.length ≤ b+2 by omega))
  have hOffset := hReadMem.sub (memLp_top_const (1 : Space →L[ℝ] Space))
  have hReadCoeff : ∀ᵐ t ∂τ, let f (x : Space) := spatialOperatorEntries (Read (t,x)-1)
      ContDiff ℝ ∞ (fun x : Space => Read (t,x)) ∧ CoordinateL2Bound f b A₀ ∧ CoordinateL2Bound f m A₁ := by
    filter_upwards [ae_timeInterior T] with t ht
    let t₀ : I := ⟨t,Ioo_subset_Icc_self ht⟩
    refine ⟨hReadSlices t₀,fun l hl => ?_,?_⟩
    · simpa only [Read,w,Real.rpow_neg_one] using (hLowRead t₀) l (show l.length ≤ b+2 by omega)
    · simpa only [Read,w,Real.rpow_neg_one] using hHighRead t₀
  have hYs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ ((Φ t).symm : Space → Space) :=
    (hYGeom₁ ⟨t,Ioo_subset_Icc_self ht⟩).1
  obtain ⟨hYwords,hCapY,hSlopeY⟩ := finite_coordinate_jacobian_slab_bounds_of_sliceJets (X := Y)
    (show 1 ≤ m by omega) hYs hYjets (fun t ht j hj hjm x =>
      (hYGeom₁ ⟨t,Ioo_subset_Icc_self ht⟩).2.2.2.2.1 j hj hjm x)
  have hDetY (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : dᵧ ≤ (Piola.jacobian ((Φ t).symm : Space → Space) x).det := by
    have h := hYGeom₁ ⟨t,Ioo_subset_Icc_self ht⟩
    exact (h.2.1 x).trans_eq (spatial_fderiv_det_eq_piola (h.1.differentiable (by simp) x))
  have hSmoothX (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (Φ t : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ (Φ t : Space → Space) x).det := by
    have h := hXGeom₁ ⟨t,Ioo_subset_Icc_self ht⟩
    exact ⟨h.1,fun x => hdₓ.trans_le (h.2.1 x)⟩
  have hWide {i : ℕ} (hl : i ≤ e) := hPmono hl
  have hWideZ {i : ℕ} (hl : i ≤ e) := hZmono hl
  have he₀ : a ≤ e := by dsimp only [e,aFix]; omega
  have he₁ : dMass ≤ e := by dsimp only [e,aFix]; omega
  have hLow0 : (3:ℝ)^(b+2)*H (b+2) ≤ P^e := calc
    _ ≤ (3:ℝ)^(b+3)*H (b+2) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity)
    _ ≤ _ := hHlow.trans (hWide he₀)
  refine ⟨hEq,hVelMem,hγMem,?_⟩
  apply hPhysical hT hP hbm.le (fun t => (Φ t).symm) hYd hYmeas hYs
    hdᵧ hJᵧ hKᵧ hY₀ hY₁ hLᵧ hJᵧK (hKᵧP.trans (hWide he₀)) (hdᵧP.trans (hWide he₀))
    (hY₀P.trans (hWide he₀)) hH₀ (hY₁P.trans (mul_le_mul_of_nonneg_right (hWideZ he₀) hH₀)) hDetY hSmoothX
    hYwords hCapY hSlopeY
    ((ae_timeInterior T).mono fun t ht => hYGeom₀ ⟨t,Ioo_subset_Icc_self ht⟩)
    ((ae_timeInterior T).mono fun t ht => hYGeom₁ ⟨t,Ioo_subset_Icc_self ht⟩)
    c J hPres hMassMeas hMassPos hwAll
    flow mass hN hJv hLower hVelMem hEq p hp hSub hIdentity hOffset hA₀ hA₁ hReadCoeff
    (hSae.mono fun z hz => (hρRange z (hClosed hz)).1) hγMem Bg Γ E hBg hΓ hBgRep hΓRep
    hvs hc hγSlice hLow0 le_rfl ((by linarith only [hTπ] : T/Real.pi ≤ P^a).trans (hWide he₀))
    hFbase hRhs (le_add_of_nonneg_left hFtop) ((by linarith only [hCost₀] : A₀ ≤ P^dMass).trans (hWide he₁))
    (hCost₁.trans (mul_le_mul_of_nonneg_right (hWideZ he₁) hH₀))
    (hLabelLo.trans (mul_le_mul_of_nonneg_right (hWide (by dsimp only [e]; omega)) hFbase))
    (hLabelHi.trans (mul_le_mul_of_nonneg_right (hWideZ (by dsimp only [e]; omega)) hRhs))

end ChaplyginBlowup.Acoustic
