import ChaplyginBlowup.JacobiPiolaVelocityJets
import ChaplyginBlowup.JacobiPiolaVelocityTrace
import ChaplyginBlowup.ClosedSlabPullbackTraceJets
import ChaplyginBlowup.JacobiOrdinaryExistence
import ChaplyginBlowup.JacobiPhysicalDifference

/-! A finite Sobolev velocity trace of the original displacement. The
fixed projected equation, the derivative family and its time trace
all come from the given two-source weak solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 19500000 in
theorem exists_jacobiLabelVelocity_traceJets {T a k κ C Cb : ℝ} (hT : 0 < T) (n : ℕ)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hκ : 0 < κ) (hC : 0 < C) (hCb : 0 ≤ Cb)
    {O V : Set SpaceTime} (hO : IsOpen O) (hV : IsOpen V)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hb : ContDiffOn ℝ ∞ b V)
    (hPos : ∀ y ∈ V, 0 < ρ y) (hMap : MapsTo (flowLift X) O V)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, IsUnit (velocityJacobian X (t,x)))
    (hCbd : ∀ t ∈ Icc 0 T, ∀ x,
      ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ C)
    (K B M : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hKbd : ∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2)
    (hB : ActsAsSlabCoefficient B (fun q => b (flowLift X q) • 1))
    (hBdrift : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      ‖b (flowLift X (t,x)) • velocityJacobian v (flowLift X (t,x))‖ ≤ Cb)
    (hM : ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ))
    (hP : ∀ z : Graph T SpatialL2, z ∈ H10 T → ‖M z.fst‖ ≤ a*‖M z.snd‖)
    (hMargin : κ ≤ 1-k*a^2-‖B‖*a-Cb*a^2)
    (hUm : MemLp (massScaledFlowJacobian X ρ) ⊤ (labelSlabMeasure T))
    (hJm : MemLp (velocityJacobian v ∘ flowLift X) ⊤ (labelSlabMeasure T))
    (g₀ g₁ : TimeL2 T SpatialL2) {G₀ G₁ : SpaceTime → Space}
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      g₀ t x = pullNormalised X ρ G₀ (t,x))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      g₁ t x = pullNormalised X ρ G₁ (t,x))
    (z : Graph T SpatialL2) (hz : solvesJacobiLabel X v ρ b G₀ G₁ z)
    (S₀ : List Space → spaceFirstL2 T) (S₁ : List Space → Trace T SpatialL2)
    (hS₀ : HasSpatialWeakDerivativesTo n S₀) (hS₀base : S₀ [] = slabSpatialSlices T g₀)
    (hS₁ : ∀ t, HasSpatialWeakDerivativesTo n (fun l => S₁ l t))
    (hS₁base : traceToLp hT.le (S₁ []) = g₁) :
    let A := massScaledFlowJacobian X ρ
    let A' (w : SpaceTime) := (A w).adjoint
    let E (w : SpaceTime) := (A w).adjoint.comp (velocityJacobian v (flowLift X w)).adjoint
    let H (w : SpaceTime) := piolaKinetic (lagrangianMass X ρ w) (velocityJacobian X w)
    let D (w : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ w) (velocityJacobian X w)
      (velocityJacobian v (flowLift X w)) (b (flowLift X w))
    let der (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    (∀ F ∈ ({A,A',E,H,D} : Set (SpaceTime → Space →L[ℝ] Space)),
      (∀ l : List Space, l.length ≤ n → ∃ M₀ : ℝ≥0,
        ∀ w ∈ (slabInterior T : Set SpaceTime), ‖der F l w‖ ≤ M₀) ∧
      (∀ l : List Space, l.length < n → ∃ M₁ : ℝ≥0, ∀ w ∈ (slabInterior T : Set SpaceTime),
        ‖(fderiv ℝ (der F l) w).comp (inr ℝ ℝ Space)‖ ≤ M₁)) →
    (∀ F ∈ ({A,H} : Set (SpaceTime → Space →L[ℝ] Space)),
      ∀ l : List Space, l.length ≤ n → ∃ B' D' : ℝ, 0 ≤ D' ∧
        (∀ w ∈ Icc 0 T ×ˢ (univ : Set Space), ‖der F l w‖ ≤ B') ∧
        ∀ w ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1,0) (der F l) w‖ ≤ D') →
    ∃ (U J : SlabEndomorphism T) (y : TimeL2 T SpatialL2)
      (p u : List Space → spaceFirstL2 T) (Z : List Space → Trace T SpatialL2),
      ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      (∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖U p‖) ∧
      y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal ∧
      U y = M z.snd-J (M z.fst) ∧
      p [] = slabSpatialSlices T y ∧ u [] = slabSpatialSlices T (U y) ∧
      HasSpatialWeakDerivativesTo n p ∧ HasSpatialWeakDerivativesTo n u ∧
      (∀ l : List Space, l.length ≤ n → p l ∈ slabSpatialPiolaSubspace hT) ∧
      traceToLp hT.le (Z []) = M z.snd-J (M z.fst) ∧
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => Z l t)) ∧
      (∀ l : List Space, l.length ≤ n → slabSpatialSlices T (traceToLp hT.le (Z l)) = u l) ∧
      ∃ (G' D' : List Space → SpaceTime → Space →L[ℝ] Space)
        (hG' : ∀ l : List Space, l.length ≤ n → MemLp (G' l) ∞ (labelSlabMeasure T))
        (hD' : ∀ l : List Space, l.length ≤ n → MemLp (D' l) ∞ (labelSlabMeasure T))
        (d₀ d₁ : List Space → spaceFirstL2 T),
        (∀ l, EqOn (G' l) (der H l) (slabInterior T : Set SpaceTime)) ∧
        (∀ l, EqOn (D' l) (der D l) (slabInterior T : Set SpaceTime)) ∧
        d₀ [] = slabSpatialSlices T (U.adjoint g₁) ∧
        d₁ [] = slabSpatialSlices T ((U.adjoint.comp J.adjoint) g₁-U.adjoint g₀) ∧
        HasSpatialWeakDerivativesTo n d₀ ∧ HasSpatialWeakDerivativesTo n d₁ ∧
        (∀ l : List Space, l.length ≤ n →
          let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
          let W := slabSpatialPiolaSubspace hT
          let B' := piolaSpatialOperatorsTo hT.le n hG' hD'
          W.starProjection (B' [] (p l)) =
            W.starProjection (d₀ l+I (d₁ l)-spatialWeakCommutator B' p l)) ∧
        ∀ l : List Space, l.length ≤ n →
          (κ/(C^2*(1+a*‖J‖)^2))*‖p l‖ ≤
            ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG') p l‖+
            (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hD') p l‖ := by
  intro A A' E H D der hSpatial hTime
  have hS : (slabInterior T : Set SpaceTime) ⊆ O :=
    fun w hw' => hSlab ⟨Ioo_subset_Icc_self hw'.1,hw'.2⟩
  have hMass (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : 0 < lagrangianMass X ρ (t,x) :=
    hw (t,x) (hSlab ⟨ht,mem_univ x⟩)
  have hFixed := exists_jacobiLabelFixedEquation hT ha hk hκ hC hCb hV hv hρ hPos hMap hSlab
    f m hMass hInv hCbd K B M hK hKbd hB hBdrift hM hP hMargin hUm hJm g₀ g₁ hg₀ hg₁ z hz
  rcases hFixed with ⟨U,J,hU,hJ,hAdj,hMixed,hGram,hDrift,hCo,η,_,hη,hEq,hVel⟩
  let y := (mapGraph T PiolaSolenoidal.subtypeL η).snd
  have hJpos : 0 < 1+a*‖J‖ :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg ha (norm_nonneg J)))
  have hMargin' : 0 < κ/(C^2*(1+a*‖J‖)^2) :=
    div_pos hκ (mul_pos (pow_pos hC 2) (pow_pos hJpos 2))
  let U₁ (l : List Space) := slabSpatialSlices T (traceToLp hT.le (S₁ l))
  have hU₁ : HasSpatialWeakDerivativesTo n U₁ :=
    hasSpatialWeakDerivativesTo_slabTrace hT.le n S₁ hS₁
  have hU₁base : U₁ [] = slabSpatialSlices T g₁ := congrArg (slabSpatialSlices T) hS₁base
  have hJets := exists_jacobiPiolaVelocity_spatialJets hT hMargin' n hO hV hS hX hv hρ hb
    hMap hw U J B g₀ g₁ y hU hAdj hMixed hGram hDrift hSpatial hCo hη hEq
    S₀ U₁ hS₀base hU₁base hS₀ hU₁
  rcases hJets with ⟨p,u,hp₀,hu₀,hp,hu,hMem,G',D',hG',hD',d₀,d₁,
    hG'form,hD'form,hd₀,hd₁,hd₀reg,hd₁reg,hEq',hPNorm⟩
  have hTrace := exists_jacobiPiolaVelocity_traceJets_of_spatialEquation hT hC n hO hSlab
    hX hρ hMap hw f m hInv hCbd hG' hD' U g₁ y p u d₀ d₁ S₁
    hp hu hd₀reg hS₁ hS₁base hp₀ hu₀ hd₀ hU hAdj
    (fun l _ => hG'form l) hTime (fun l hl => ⟨hMem l hl,hEq' l hl⟩)
  rcases hTrace with ⟨Z,hZ,hReg,hZrep⟩
  have hLower := piolaMassFlow_norm_lower U hU hMass hInv hCbd
  exact ⟨U,J,y,p,u,Z,hU,hJ,hLower,hη,hVel,hp₀,hu₀,hp,hu,hMem,hZ.trans hVel,hReg,hZrep,
    G',D',hG',hD',d₀,d₁,hG'form,hD'form,hd₀,hd₁,hd₀reg,hd₁reg,hEq',hPNorm⟩

set_option maxHeartbeats 9800000 in
theorem OrdinaryJacobiSolution.velocityTrace_eq_of_labelGraph {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
    (S : OrdinaryJacobiSolution X v ρ b G)
    (hPres : MeasurePreserving (flowLift X)
      (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    (hA : MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ))
    {J : SlabEndomorphism T} (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (U : Trace T SpatialL2)
    (hU : traceToLp hT.le U = S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst)) :
    U = trace hT S.velocityGraph := by
  let ξ := S.kinematics.ξ
  let Dξ := S.kinematics.Dξ
  let μ := slabMassMeasure T ρ
  let A := operatorFieldOnL2 μ (hA.toLp (velocityJacobian v))
  have hξ : L ξ = S.massScaling S.displacement.fst :=
    normalisedJacobi_eq_of_pullback L hL S.kinematics.ξ_pullback
  have hDξ : L Dξ = S.massScaling S.displacement.snd :=
    normalisedJacobi_eq_of_pullback L hL S.kinematics.Dξ_pullback
  have hA₀ : L (A ξ) = J (L ξ) :=
    normalisedSlab_coefficient_apply hPres hwm hwp L hL hA hJ ξ
  have hV : S.velocity = Dξ-A ξ := by
    apply Lp.ext
    filter_upwards [S.kinematics.velocity_ae,Lp.coeFn_sub Dξ (A ξ),
      operatorFieldOnL2_ae μ (hA.toLp (velocityJacobian v)) ξ,hA.coeFn_toLp]
      with z hz ha hm hB
    rw [ha,Pi.sub_apply,show A ξ z = _ from hm,hB]
    exact hz
  have hGraph : L S.velocity = (S.velocityGraph : Graph T SpatialL2).fst :=
    normalisedJacobi_eq_of_pullback L hL S.velocity_pullback
  apply traceToLp_injective_of_pos hT
  rw [trace_toLp hT,← hGraph,hU,hV,map_sub,hA₀,hξ,hDξ]

set_option maxHeartbeats 13500000 in
theorem exists_jacobiLabelVelocity_traceJets_of_massNormalised {T : ℝ} (hT : 0 < T)
    (n : ℕ) {O V : Set SpaceTime} (hO : IsOpen O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {X u : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hρ : ContDiffOn ℝ ∞ ρ V)
    (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (Z : List Space → Trace T SpatialL2)
    (hZ : ∀ t, HasSpatialWeakDerivativesTo n (fun l => Z l t))
    (hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      traceExtension hT.le (Z []) t a = pullNormalised X ρ u (t,a)) :
    let A (w : SpaceTime) := (Real.sqrt (lagrangianMass X ρ w))⁻¹ •
      ContinuousLinearMap.id ℝ Space
    let J (l : List Space) := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) A
    (∀ l : List Space, l.length ≤ n → ∃ C D : ℝ, 0 ≤ D ∧
      (∀ w ∈ Icc 0 T ×ˢ (univ : Set Space), ‖J l w‖ ≤ C) ∧
      ∀ w ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1,0) (J l) w‖ ≤ D) →
    ∃ U : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        traceExtension hT.le (U []) t a = u (flowLift X (t,a))) ∧
      (Z [] (leftEndpoint hT.le) = 0 → U [] (leftEndpoint hT.le) = 0) ∧
      ∀ t : Icc (0:ℝ) T, ∀ᵐ a ∂(volume : Measure Space), U [] t a = A (t,a) (Z [] t a) := by
  intro A J hReg
  have hA : ContDiffOn ℝ ∞ A O :=
    (((lagrangianMass_contDiffOn hO hX hρ hMap).sqrt (fun w hw' => (hw w hw').ne')).inv
      (fun w hw' => (Real.sqrt_pos.2 (hw w hw')).ne')).smul contDiffOn_const
  obtain ⟨M,hM,hDer⟩ := exists_orderedSlabCoefficient_traceOperators n hO hSlab hA hReg
  obtain ⟨U,hU,hNil⟩ := exists_orderedSlab_product_traceJets n M hDer Z hZ
  have hBase (t : Icc (0:ℝ) T) : ∀ᵐ a ∂(volume : Measure Space), U [] t a = A (t,a) (Z [] t a) := by
    rw [hNil]
    exact hM t [] (Nat.zero_le n) (Z [] t)
  refine ⟨U,hU,?_,fun h => by rw [hNil,h,map_zero],hBase⟩
  filter_upwards [hRep,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
    with t ht hI
  let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self hI⟩
  have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
  change ∀ᵐ a ∂(volume : Measure Space), Z [] (projIcc 0 T hT.le t) a =
    pullNormalised X ρ u (t,a) at ht
  rw [hs] at ht
  change ∀ᵐ a ∂(volume : Measure Space), U [] (projIcc 0 T hT.le t) a = _
  rw [hs,hNil]
  filter_upwards [hM s [] (Nat.zero_le n) (Z [] s),ht] with a ha hZa
  rw [ha,hZa]
  have hPos : 0 < Real.sqrt (lagrangianMass X ρ (t,a)) :=
    Real.sqrt_pos.2 (hw _ (hSlab ⟨s.property,mem_univ a⟩))
  change A (t,a) (pullNormalised X ρ u (t,a)) = u (flowLift X (t,a))
  simp only [A,pullNormalised,smul_apply,id_apply,smul_smul,inv_mul_cancel₀ hPos.ne',one_smul]

set_option maxHeartbeats 11500000 in
theorem exists_jacobiEulerianVelocity_traceJets_of_labelTrace {T : ℝ} (hT : 0 < T)
    (Y : ℝ → Space ≃ₜ Space)
    (hYC : ContinuousOn (fun z : SpaceTime => Y z.1 z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (hXC : ContinuousOn (fun z : SpaceTime => (Y z.1).symm z.2)
      (Icc 0 T ×ˢ (univ : Set Space)))
    (hY : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (Y t : Space → Space))
    (hX : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ ((Y t).symm : Space → Space))
    (hQ : ∀ t ∈ Icc 0 T, Measure.QuasiMeasurePreserving (Y t : Space → Space) volume volume)
    {m : ℝ} (hm : 0 < m)
    (hLo : ∀ t ∈ Icc 0 T, ∀ x, m ≤ (fderiv ℝ (Y t : Space → Space) x).det)
    (hJ : ∀ t ∈ Icc 0 T, ∀ x, 0 < (fderiv ℝ ((Y t).symm : Space → Space) x).det)
    (b : Space → Fin 3 → List Space → ℝ) (L : Space → Fin 3 → List Space → ℝ≥0) :
    let A (e : Space) (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      ((fderiv ℝ (Y t : Space → Space) x) e i) • ContinuousLinearMap.id ℝ Space
    (∀ e i t l x, ‖orderedDerivative l (A e i t) x‖ ≤ b e i l) →
    (∀ e i l (t s : Icc (0:ℝ) T) x,
      ‖orderedDerivative l (A e i t) x-orderedDerivative l (A e i s) x‖ ≤ L e i l*dist t s) →
    ∀ (n : ℕ) (Z : List Space → Trace T SpatialL2) (u : SpaceTime → Space),
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => Z l t)) →
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        traceExtension hT.le (Z []) t a = u (t,(Y t).symm a)) →
      ∃ U : List Space → Trace T SpatialL2,
        (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) ∧
        (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
          traceExtension hT.le (U []) t x = u (t,x)) ∧
      (Z [] (leftEndpoint hT.le) = 0 → U [] (leftEndpoint hT.le) = 0) ∧
      ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), U [] t x = Z [] t (Y t x) := by
  intro A hB hL n Z u hZ hRep
  obtain ⟨U,hU,hPull,hZero⟩ :=
    exists_closedSlabPullback_traceJets hT Y hYC hXC hY hX hQ hm hLo hJ b L hB hL n Z hZ
  refine ⟨U,hU,?_,hZero,hPull⟩
  filter_upwards [hRep,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
    with t ht hI
  let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self hI⟩
  have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
  have hEq : (fun a => Z [] s a) =ᵐ[volume] fun a => u (t,(Y t).symm a) := by
    change ∀ᵐ a ∂(volume : Measure Space), Z [] (projIcc 0 T hT.le t) a = _
      at ht
    rw [hs] at ht
    exact ht
  have hEq' := (hQ t s.property).ae_eq_comp hEq
  change ∀ᵐ x ∂(volume : Measure Space), U [] (projIcc 0 T hT.le t) x = _
  rw [hs]
  filter_upwards [hPull s,hEq'] with x hux hzx
  rw [hux,show Z [] s (Y t x) = u (t,(Y t).symm (Y t x)) from hzx,Homeomorph.symm_apply_apply]

end ChaplyginBlowup.Acoustic
