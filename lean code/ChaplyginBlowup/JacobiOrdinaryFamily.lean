import ChaplyginBlowup.JacobiOrdinaryFamilyReflection
import ChaplyginBlowup.JacobiOrdinaryDifference
import ChaplyginBlowup.LagrangianFlowConstraint
import ChaplyginBlowup.NormalisedSlabEquivalence
import ChaplyginBlowup.JacobiVelocityMap
import ChaplyginBlowup.JacobiPhysicalTrace

/-! Use one fixed physical background to solve the ordinary Jacobi
equation for every force. Both velocity estimates refer to that family. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14500000 in
theorem exists_ordinaryJacobiFamily_of_contDiffTwo_with_reflection {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hXm : Measurable X)
    (hYm : Measurable Y)
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Icc 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x)
    (hXs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun a : Space => X (t,a)))
    (hYs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x)))
    (hρs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => ρ (t,x)))
    (hYc : ContinuousOn Y (Icc 0 T ×ˢ (univ : Set Space)))
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    {c C Kγ Kv Kd K₀ b₀ c₀ k κ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρbd : ∀ y ∈ Icc 0 T ×ˢ (univ : Set Space), c ≤ ρ y ∧ ρ y ≤ C)
    {Bγ : ℝ → ℝ} (hBγ : IntervalIntegrable Bγ volume 0 T)
    (hγmaj : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ Bγ t)
    (hKγ : 0 ≤ Kγ) (hγbd : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ Kγ)
    (hKv : 0 ≤ Kv) (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ Kv)
    (hKd : 0 ≤ Kd) (hD : ∀ᵐ y ∂slabVolume T, ‖velocityJacobian v y - (relativeMassResidual ρ v y / 2) • 1‖ ≤ Kd)
    (hK₀ : 0 ≤ K₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) (hk : 0 ≤ k) (hκ : 0 < κ)
    (hbm : AEStronglyMeasurable b (slabVolume T))
    (hKbd : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ K₀)
    (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀)
    (hCb : ∀ᵐ y ∂slabVolume T, ‖b y • velocityJacobian v y‖ ≤ c₀)
    (hQuadratic : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q,q⟫ ≤ k * ‖q‖ ^ 2) :
    let R := ∫ s in 0..T, Bγ s
    let a := (T / Real.pi) * Real.exp (R / 2)
    let traceBound := 2 * (Real.sqrt T / κ * Real.exp R * (1+T*Kv) * (1+T*(Kd+b₀)))
    κ ≤ 1-k*a^2-b₀*a-c₀*a^2 →
    ∃ J : (G : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ b G,
      (∀ G : MassSlabL2 T ρ, ∃ η dη : TimeL2 T SpatialL2,
        Nonempty (PhysicalJacobiKinematics X v ρ η dη (J G).velocity) ∧
        ‖dη‖ ≤ (a/κ)*‖G‖ ∧ ‖η‖ ≤ a*‖dη‖) ∧
      (∀ G, ‖(J G).kinematics.Dξ‖ ≤ (a/κ)*‖G‖ ∧
        ‖(J G).kinematics.ξ‖ ≤ a*‖(J G).kinematics.Dξ‖) ∧
      (∀ G, ‖trace hT (J G).velocityGraph‖ ≤ traceBound*‖G‖) ∧
      (∀ G, ∃ W : Trace T SpatialL2, ‖W‖ ≤ ((Real.sqrt c)⁻¹*traceBound)*‖G‖ ∧
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
          traceExtension hT.le W t x = (J G).velocity (t,x)) ∧
      (J 0).velocity = 0 ∧
      (∀ G H, (J (G-H)).velocity = (J G).velocity-(J H).velocity) ∧
      ∀ (hvOdd : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
        (hρEven : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ρ (t,-x) = ρ (t,x))
        (hbEven : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, b (t,-x) = b (t,x))
        (_hXOdd : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, X (t,-x) = -X (t,x)),
      ∀ G : MassSlabL2 T ρ,
        let S := soundMassSlabReflection (soundMassSlabReflection_measurePreserving (T := T) hρm hρEven)
        (J (S G)).velocity = S (J G).velocity := by
  intro R a traceBound hMargin
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  let I := Icc 0 T ×ˢ (univ : Set Space)
  have hSI : S ⊆ I := fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hUi : S ⊆ U := hSI.trans hUs
  have hXY (z : SpaceTime) (hz : z ∈ S) : flowLift Y (flowLift X z) = z :=
    Prod.ext rfl (hInv z.1 (Ioo_subset_Icc_self hz.1) z.2).2
  have hYX (z : SpaceTime) (hz : z ∈ S) : flowLift X (flowLift Y z) = z :=
    Prod.ext rfl (hInv z.1 (Ioo_subset_Icc_self hz.1) z.2).1
  have hρ₀ (x : Space) : c ≤ ρ (0,x) ∧ ρ (0,x) ≤ C :=
    hρbd (0,x) ⟨left_mem_Icc.mpr hT.le,mem_univ x⟩
  have hOrd (G : MassSlabL2 T ρ) := exists_ordinaryJacobiSolution_of_contDiffTwo hT hO hU hX hXm hYm hv hρ hρm
    hρpos hmap hflow hinit hSlab hUi hXY hYX (fun t ht => hXs ⟨t,Ioo_subset_Icc_self ht⟩) hYs hρs f m
    hc hC hρ₀ (fun z hz => hρbd z (hSI hz)) hBγ hγmaj hKγ hγbd hKv hA hKd hD hK₀ hb₀ hc₀ hk hκ
    hbm hKbd hb hCb hQuadratic G hMargin
  choose J hVal hDer hTrace hUnique using hOrd
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : S ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hDet (z : SpaceTime) (hz : z ∈ S) :
      0 ≤ (Piola.jacobian (fun a => X (z.1,a)) z.2).det :=
    (flowDeterminant_pos_of_contDiffTwo hO hU hX hv hmap hflow hinit
      (fun t ht => hSlab ⟨ht,mem_univ z.2⟩) (Ioo_subset_Icc_self hz.1)).le
  have hBij (t : ℝ) (ht : t ∈ Ioo 0 T) : Function.Bijective (fun a => X (t,a)) := by
    refine ⟨?_,?_⟩
    · intro a b hab
      have hLeft (x : Space) : Y (t,X (t,x)) = x :=
        congrArg Prod.snd (hXY (t,x) ⟨ht,mem_univ x⟩)
      exact (hLeft a).symm.trans ((congrArg (fun y => Y (t,y)) hab).trans (hLeft b))
    · intro x
      exact ⟨Y (t,x),congrArg Prod.snd (hYX (t,x) ⟨ht,mem_univ x⟩)⟩
  have hPres := measurePreserving_flowLift_mass_of_differentiableAt hXm
    (fun z hz => (hX.contDiffAt (hO.mem_nhds (hOs hz))).differentiableAt (by norm_num)) hBij hDet hρm
    (fun y hy => (hρpos y (hUi hy)).le)
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ.continuousOn hmap).mono hOs).aemeasurable hSm
  have hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono fun z hz => (lagrangianMass_pos_le_of_flow_of_contDiffTwo hT.le
      hO hU hX hv hρ hρpos hmap hflow hinit hSlab (fun x => (hρ₀ x).2) hBγ hγmaj
      z.1 (Ioo_subset_Icc_self hz.1) z.2).1
  have hXq := quasiMeasurePreserving_flowLift_volume hPres hwm hwp
  obtain ⟨Q,hQ⟩ := exists_flowSolenoidalConstraint_of_contDiffTwo hKv hO hU hX hv hmap hflow hinit hSlab hA
  obtain ⟨K,B,D,_,_,_,hOp⟩ :=
    exists_jacobiSlabOperators_of_contDiffTwo hK₀ hb₀ hc₀ hU hUi hXq hv hρ
      (fun y hy => (hρpos y hy).ne') hbm hKbd hb hCb hQuadratic
  obtain ⟨L,hL⟩ := exists_normalisedSlabL2Equiv hPres hYm hXY hwm hwp
  have hDifference (G H : MassSlabL2 T ρ) :
      Nonempty (PhysicalJacobiKinematics X v ρ
        ((J (G-H)).massScaling (J (G-H)).displacement.fst)
        ((J (G-H)).massScaling (J (G-H)).displacement.snd)
        ((J G).velocity-(J H).velocity)) :=
    (J G).physicalDifference (J H) (J (G-H)) (hUnique (G-H)) Q K B D hQ hOp L hL
  have hTraceNorm (G : MassSlabL2 T ρ) : ‖trace hT (J G).velocityGraph‖ ≤ traceBound*‖G‖ := by
    simpa only [traceBound,mul_assoc] using hTrace G
  have hDetClosed (z : SpaceTime) (hz : z ∈ I) : 0 < (velocityJacobian X z).det := by
    have hxs := hXs ⟨z.1,hz.1⟩
    have h := flowDeterminant_pos_of_contDiffTwo hO hU hX hv hmap hflow hinit
      (fun t ht => hSlab ⟨ht,mem_univ z.2⟩) hz.1
    rw [Piola.jacobian_eq_matrix (hxs.differentiable (by simp) z.2),LinearMap.det_toMatrix] at h
    exact h
  have hPhysical := ordinaryJacobiFamily_physicalTrace_of_contDiffTwo hT hc hO hX hSlab hXs
    hYc (hρ.continuousOn.mono hUs)
    (fun z hz => (hρbd z hz).1) hDetClosed hInv J hTraceNorm
  have hZero : (J 0).velocity = 0 := by
    let Z := J 0
    have hTr : trace hT Z.velocityGraph = 0 := by
      apply norm_le_zero_iff.mp
      simpa only [norm_zero,mul_zero] using hTrace 0
    have hEq := normalisedJacobi_eq_of_pullback L hL Z.velocity_pullback
    have he : L Z.velocity = 0 := by
      rw [hEq,← trace_toLp hT Z.velocityGraph,hTr,map_zero]
    exact L.injective (he.trans (L.map_zero.symm))
  refine ⟨J,?_,?_,hTraceNorm,hPhysical,hZero,?_,?_⟩
  · intro G
    let W := J G
    exact ⟨W.massScaling W.displacement.fst,W.massScaling W.displacement.snd,⟨W.kinematics⟩,
      hDer G,hVal G⟩
  · intro G
    rw [(J G).kinematics.Dξ_norm,(J G).kinematics.ξ_norm]
    exact ⟨hDer G,hVal G⟩
  · intro G H
    obtain ⟨K⟩ := hDifference G H
    exact (J (G-H)).kinematics.velocity_unique K L hL
  · intro hvOdd hρEven hbEven hXOdd
    exact ordinaryJacobiFamily_commutes_originReflection hρm (hv.mono hUi) (hρ.mono hUi)
      (fun z hz => hρpos z (hUi hz)) hvOdd hρEven hbEven hXOdd
      (fun t ht => (hXs ⟨t,Ioo_subset_Icc_self ht⟩).differentiable (by simp))
      hXq L hL J hUnique

set_option maxHeartbeats 14500000 in
theorem exists_ordinaryJacobiFamily_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hXm : Measurable X)
    (hYm : Measurable Y)
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Icc 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x)
    (hXs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun a : Space => X (t,a)))
    (hYs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x)))
    (hρs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => ρ (t,x)))
    (hYc : ContinuousOn Y (Icc 0 T ×ˢ (univ : Set Space)))
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    {c C Kγ Kv Kd K₀ b₀ c₀ k κ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρbd : ∀ y ∈ Icc 0 T ×ˢ (univ : Set Space), c ≤ ρ y ∧ ρ y ≤ C)
    {Bγ : ℝ → ℝ} (hBγ : IntervalIntegrable Bγ volume 0 T)
    (hγmaj : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ Bγ t)
    (hKγ : 0 ≤ Kγ) (hγbd : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ Kγ)
    (hKv : 0 ≤ Kv) (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ Kv)
    (hKd : 0 ≤ Kd) (hD : ∀ᵐ y ∂slabVolume T, ‖velocityJacobian v y - (relativeMassResidual ρ v y / 2) • 1‖ ≤ Kd)
    (hK₀ : 0 ≤ K₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) (hk : 0 ≤ k) (hκ : 0 < κ)
    (hbm : AEStronglyMeasurable b (slabVolume T))
    (hKbd : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ K₀)
    (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀)
    (hCb : ∀ᵐ y ∂slabVolume T, ‖b y • velocityJacobian v y‖ ≤ c₀)
    (hQuadratic : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q,q⟫ ≤ k * ‖q‖ ^ 2) :
    let R := ∫ s in 0..T, Bγ s
    let a := (T / Real.pi) * Real.exp (R / 2)
    let traceBound := 2 * (Real.sqrt T / κ * Real.exp R * (1+T*Kv) * (1+T*(Kd+b₀)))
    κ ≤ 1-k*a^2-b₀*a-c₀*a^2 →
    ∃ J : (G : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ b G,
      (∀ G : MassSlabL2 T ρ, ∃ η dη : TimeL2 T SpatialL2,
        Nonempty (PhysicalJacobiKinematics X v ρ η dη (J G).velocity) ∧
        ‖dη‖ ≤ (a/κ)*‖G‖ ∧ ‖η‖ ≤ a*‖dη‖) ∧
      (∀ G, ‖(J G).kinematics.Dξ‖ ≤ (a/κ)*‖G‖ ∧
        ‖(J G).kinematics.ξ‖ ≤ a*‖(J G).kinematics.Dξ‖) ∧
      (∀ G, ‖trace hT (J G).velocityGraph‖ ≤ traceBound*‖G‖) ∧
      (∀ G, ∃ W : Trace T SpatialL2, ‖W‖ ≤ ((Real.sqrt c)⁻¹*traceBound)*‖G‖ ∧
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
          traceExtension hT.le W t x = (J G).velocity (t,x)) ∧
      (J 0).velocity = 0 ∧
      (∀ G H, (J (G-H)).velocity = (J G).velocity-(J H).velocity) := by
  intro R a traceBound hMargin
  obtain ⟨J,hKinematics,hKinematicNorms,hTrace,hPhysical,hZero,hSub,_⟩ :=
    exists_ordinaryJacobiFamily_of_contDiffTwo_with_reflection hT hO hU hX hXm hYm hv hρ hρm hρpos hmap hflow hinit hSlab hUs hInv
      hXs hYs hρs hYc f m hc hC hρbd hBγ hγmaj hKγ hγbd hKv hA hKd hD hK₀ hb₀ hc₀ hk hκ
      hbm hKbd hb hCb hQuadratic hMargin
  exact ⟨J,hKinematics,hKinematicNorms,hTrace,hPhysical,hZero,hSub⟩

set_option maxHeartbeats 14500000 in
theorem exists_ordinaryJacobiFamily {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hXm : Measurable X)
    (hY : ContDiffOn ℝ ∞ Y U) (hYm : Measurable Y)
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Icc 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x)
    (hunit : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hFw : HasBoundedTimeDerivativesOnSlab T (velocityJacobian X))
    (hIp : HasBoundedTimeDerivativesOnSlab T (inverseFlowJacobian X))
    (hGd : HasBoundedTimeDerivativesOnSlab T (velocityJacobian v ∘ flowLift X))
    (hRbound : HasBoundedTimeDerivativesOnSlab T (massNormalisationCoefficient X ρ))
    (hΓbound : HasBoundedTimeDerivativesOnSlab T (halfMassResidualCoefficient X v ρ))
    {c C Kγ Kv Kd K₀ b₀ c₀ k κ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρbd : ∀ y ∈ Icc 0 T ×ˢ (univ : Set Space), c ≤ ρ y ∧ ρ y ≤ C)
    {Bγ : ℝ → ℝ} (hBγ : IntervalIntegrable Bγ volume 0 T)
    (hγmaj : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ Bγ t)
    (hKγ : 0 ≤ Kγ) (hγbd : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ Kγ)
    (hKv : 0 ≤ Kv) (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ Kv)
    (hKd : 0 ≤ Kd) (hD : ∀ᵐ y ∂slabVolume T, ‖velocityJacobian v y - (relativeMassResidual ρ v y / 2) • 1‖ ≤ Kd)
    (hK₀ : 0 ≤ K₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) (hk : 0 ≤ k) (hκ : 0 < κ)
    (hbm : AEStronglyMeasurable b (slabVolume T))
    (hKbd : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ K₀)
    (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀)
    (hCb : ∀ᵐ y ∂slabVolume T, ‖b y • velocityJacobian v y‖ ≤ c₀)
    (hQuadratic : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q,q⟫ ≤ k * ‖q‖ ^ 2) :
    let R := ∫ s in 0..T, Bγ s
    let a := (T / Real.pi) * Real.exp (R / 2)
    let traceBound := 2 * (Real.sqrt T / κ * Real.exp R * (1+T*Kv) * (1+T*(Kd+b₀)))
    κ ≤ 1-k*a^2-b₀*a-c₀*a^2 →
    ∃ J : (G : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ b G,
      (∀ G : MassSlabL2 T ρ, ∃ η dη : TimeL2 T SpatialL2,
        Nonempty (PhysicalJacobiKinematics X v ρ η dη (J G).velocity) ∧
        ‖dη‖ ≤ (a/κ)*‖G‖ ∧ ‖η‖ ≤ a*‖dη‖) ∧
      (∀ G, ‖trace hT (J G).velocityGraph‖ ≤ traceBound*‖G‖) ∧
      (∀ G, ∃ W : Trace T SpatialL2, ‖W‖ ≤ ((Real.sqrt c)⁻¹*traceBound)*‖G‖ ∧
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
          traceExtension hT.le W t x = (J G).velocity (t,x)) ∧
      (J 0).velocity = 0 ∧
      (∀ G H, (J (G-H)).velocity = (J G).velocity-(J H).velocity) := by
  have hXs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun a : Space => X (t,a)) :=
    contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun a _ => hSlab ⟨t.property,mem_univ a⟩))
  have hYs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun x : Space => Y (t,x)) :=
    contDiffOn_univ.mp (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hUs ⟨Ioo_subset_Icc_self ht,mem_univ x⟩))
  have hρs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun x : Space => ρ (t,x)) :=
    contDiffOn_univ.mp (hρ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hUs ⟨Ioo_subset_Icc_self ht,mem_univ x⟩))
  obtain ⟨f⟩ := exists_flowSpatialFamily hO hU hX hv hmap hflow hSlab hunit hFw hIp hGd
  obtain ⟨m⟩ := exists_massSpatialFamily hO hU hX hv hρ hρpos hmap hflow hSlab hw hRbound hΓbound
  intro R a traceBound hMargin
  obtain ⟨J,hKinematics,_,hTrace,hPhysical,hZero,hSub⟩ := exists_ordinaryJacobiFamily_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hXm hYm (hv.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (hρ.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hρm
    hρpos hmap hflow hinit hSlab hUs hInv hXs hYs hρs (hY.continuousOn.mono hUs) f m
    hc hC hρbd hBγ hγmaj hKγ hγbd hKv hA hKd hD hK₀ hb₀ hc₀ hk hκ hbm hKbd hb hCb hQuadratic hMargin
  exact ⟨J,hKinematics,hTrace,hPhysical,hZero,hSub⟩

end ChaplyginBlowup.Acoustic
