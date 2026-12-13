import ChaplyginBlowup.JacobiOrdinaryKinematics
import ChaplyginBlowup.JacobiFlowMassBounds
import ChaplyginBlowup.JacobiPhysicalBoundedCoefficients
import ChaplyginBlowup.SlabCoefficientBounds

/-! The ordinary source is solved on the actual Eulerian slab with a genuine velocity trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational ChaplyginBlowup.Helmholtz

/-- The same displacement, physical velocity, pressure gradient and time graph. -/
structure OrdinaryJacobiSolution {T : ℝ} (X v : SpaceTime → Space) (ρ b : SpaceTime → ℝ)
    (G : MassSlabL2 T ρ) where
  displacement : Graph T SpatialL2
  displacement_equation : solvesJacobiLabel X v ρ b (G : SpaceTime → Space) 0 displacement
  massScaling : SlabEndomorphism T
  massScaling_rep : ActsAsSlabCoefficient massScaling (massNormalisationCoefficient X ρ)
  velocity : MassSlabL2 T ρ
  velocityGraph : H1 (E := SpatialL2) T
  velocity_pullback : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
    (velocityGraph : Graph T SpatialL2).fst t a = pullNormalised X ρ velocity (t,a)
  velocity_divergence : IsMassSolenoidal (T := T) ρ velocity
  pressureGradient : SpaceTime → Space
  pressureGradient_memLp : MemLp pressureGradient 2 (slabMassMeasure T ρ)
  momentum_equation : IsOrdinaryJacobiMomentum (T := T) v ρ b G velocity pressureGradient
  pressure_projection : ∀ᵐ t ∂timeMeasure T,
    let μ := massMeasure (fun x : Space => ρ (t,x))
    let H := ordinaryJacobiPressureForcing v ρ b G velocity
    ∃ (hH : MemLp (fun x : Space => H (t,x)) 2 μ)
      (hπ : MemLp (fun x : Space => pressureGradient (t,x)) 2 μ)
      (hρt : Continuous (fun x : Space => ρ (t,x))),
      hπ.toLp (fun x => pressureGradient (t,x)) = projection μ (hH.toLp (fun x => H (t,x))) ∧
      let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρt
      ∃ β : Potential, (β,hπ.toLp (fun x => pressureGradient (t,x))) ∈ homogeneousSpace μ
  kinematics : PhysicalJacobiKinematics X v ρ
    (massScaling displacement.fst) (massScaling displacement.snd) velocity

set_option maxHeartbeats 14000000 in
/-- The actual two-endpoint displacement and its ordinary Eulerian solution
with two joint derivatives and the represented spatial operators. -/
theorem exists_ordinaryJacobiSolution_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hXm : Measurable X)
    (hYm : Measurable Y)
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hXY : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift X (flowLift Y y) = y)
    (hXs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun a : Space => X (t,a)))
    (hYs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x)))
    (hρs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => ρ (t,x)))
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    {c C Kγ Kv Kd K₀ b₀ c₀ k κ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρ₀ : ∀ a, c ≤ ρ (0,a) ∧ ρ (0,a) ≤ C)
    (hρbd : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), c ≤ ρ y ∧ ρ y ≤ C)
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
    (hQuadratic : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q,q⟫ ≤ k * ‖q‖ ^ 2)
    (G : MassSlabL2 T ρ) :
    let R := ∫ s in 0..T, Bγ s
    let a := (T / Real.pi) * Real.exp (R / 2)
    κ ≤ 1 - k * a ^ 2 - b₀ * a - c₀ * a ^ 2 →
    ∃ Z : OrdinaryJacobiSolution X v ρ b G,
      ‖Z.massScaling Z.displacement.fst‖ ≤ a * ‖Z.massScaling Z.displacement.snd‖ ∧
      ‖Z.massScaling Z.displacement.snd‖ ≤ (a / κ) * ‖G‖ ∧
      ‖trace hT Z.velocityGraph‖ ≤
        2 * (Real.sqrt T / κ * Real.exp R * (1 + T * Kv) * (1 + T * (Kd + b₀)) * ‖G‖) ∧
      ∀ z : Graph T SpatialL2, solvesJacobiLabel X v ρ b (G : SpaceTime → Space) 0 z → z = Z.displacement := by
  intro R a hMargin
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : S ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hDet (z : SpaceTime) (hz : z ∈ S) : 0 ≤ (Piola.jacobian (fun a => X (z.1,a)) z.2).det :=
    (flowDeterminant_pos_of_contDiffTwo hO hU hX hv hmap hflow hinit
      (fun t ht => hSlab ⟨ht,mem_univ z.2⟩) (Ioo_subset_Icc_self hz.1)).le
  have hBij (t : ℝ) (ht : t ∈ Ioo 0 T) : Function.Bijective (fun a => X (t,a)) := by
    refine ⟨?_,?_⟩
    · intro a b hab
      have hLeft (x : Space) : Y (t,X (t,x)) = x := congrArg Prod.snd (hXY (t,x) ⟨ht,mem_univ x⟩)
      exact (hLeft a).symm.trans ((congrArg (fun x => Y (t,x)) hab).trans (hLeft b))
    · intro x
      exact ⟨Y (t,x),congrArg Prod.snd (hYX (t,x) ⟨ht,mem_univ x⟩)⟩
  have hPres := measurePreserving_flowLift_mass_of_differentiableAt hXm
    (fun z hz => (hX.contDiffAt (hO.mem_nhds (hOs hz))).differentiableAt (by norm_num)) hBij hDet hρm
    (fun y hy => (hρpos y (hUs hy)).le)
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ.continuousOn hmap).mono hOs).aemeasurable hSm
  let C₀ := Real.sqrt (C * Real.exp R) * Real.exp (Kv * T)
  obtain ⟨hC₀,hFlowInv⟩ := sqrtMass_inverseFlowJacobian_norm_le_of_contDiffTwo hT.le hC hKv hO hU hX hv hρ
    hρpos hmap hflow hinit hSlab (fun a => (hρ₀ a).2) hBγ hγmaj hA
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : 0 < lagrangianMass X ρ (t,a) :=
    (hFlowInv t ht a).2.1
  have hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono fun z hz => hw z.1 (Ioo_subset_Icc_self hz.1) z.2
  have hXq := quasiMeasurePreserving_flowLift_volume hPres hwm hwp
  obtain ⟨K,B,_,hBbd,_,_,hOps⟩ :=
    exists_jacobiSlabOperators_of_contDiffTwo hK₀ hb₀ hc₀ hU hUs hXq hv hρ
      (fun y hy => (hρpos y hy).ne') hbm hKbd hb hCb hQuadratic
  have hK : ActsAsSlabCoefficient (T := T) K (jacobiCurvature ρ v ∘ flowLift X) :=
    fun q => (hOps q).mono fun _ ht => ht.mono fun _ ha => ha.1
  have hB : ActsAsSlabCoefficient (T := T) B (fun z => b (flowLift X z) • 1) := by
    intro q
    filter_upwards [hOps q] with t ht
    filter_upwards [ht] with x hx
    simpa only [smul_apply,one_apply_eq_self] using hx.2.1
  obtain ⟨hAρ,hγb,hAb,hA₂⟩ := jacobiPhysicalBoundedCoefficients_of_contDiffTwo hU hUs hv hρ hρpos hYX hA hγbd hbm hb
  obtain ⟨M₀,hM₀,z,hz,hVal,hDer,hUniq⟩ := exists_jacobiLabelDisplacement_of_contDiffTwo (b := b) hT
    hO hU hX hXm hv hρ hρm hρpos hmap hflow hinit hSlab hUs hBij hc hC hρ₀ hBγ hγmaj
    hKγ hγbd hKv hA hK₀ hb₀ hc₀ hk hκ hbm hKbd hb hCb hQuadratic (Lp.memLp G)
    (show MemLp (0 : SpaceTime → Space) 2 (slabMassMeasure T ρ) from MemLp.zero) hMargin
  obtain ⟨L,M,J,Γ,P,r,u,π,hL,hM,hJ,hΓ,hP,hPr,hLu,hVel,hEq,hπ,hMu,hMom,hPot⟩ :=
    exists_ordinaryJacobiMomentum_of_displacement_of_contDiffTwo hT hO hU hX hYm hv hρ hXs hYs hρs hρpos hmap hflow hSlab hUs hXY hYX
      hw (fun t ht a => (hFlowInv t ht a).1) hC₀ (fun t ht a => (hFlowInv t ht a).2.2)
      hPres hc hρbd f m K B hK hB hγb hAb hA₂ G z hz
  have hM₀rep : ActsAsSlabCoefficient M₀ (massNormalisationCoefficient X ρ) := by
    intro q
    simpa only [massNormalisationCoefficient,massScaleLabelPath,smul_apply,one_apply_eq_self] using hM₀ q
  have hMM : M₀ = M := slabCoefficient_unique hM₀rep hM
  rw [hMM] at hVal hDer
  have hG : Real.sqrt (∫ y, ‖G y‖ ^ 2 ∂slabMassMeasure T ρ) = ‖G‖ := by
    rw [← Real.sqrt_sq (norm_nonneg G), ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hDnorm : ‖M z.snd‖ ≤ (a / κ) * ‖G‖ := by
    simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),integral_zero,Real.sqrt_zero,
      add_zero,hG] at hDer
    rwa [div_mul_eq_mul_div]
  have hJbd : ‖J‖ ≤ Kv := by
    apply slabCoefficient_norm_le hKv hJ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Eventually.of_forall fun x => hA (t,x) ⟨Ioc_subset_Icc_self ht,mem_univ x⟩
  have hd : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      ‖velocityJacobian v (flowLift X (t,a)) - halfMassResidualCoefficient X v ρ (t,a)‖ ≤ Kd := by
    have hd := hXq.ae hD
    rw [slabVolume_eq_prod] at hd
    exact Measure.ae_ae_of_ae_prod hd
  have hDrift := add_le_add (slabCoefficient_norm_le hKd (slabCoefficient_sub hJ hΓ) hd) hBbd
  have hR : 0 ≤ R := intervalIntegral.integral_nonneg hT.le
    (fun t ht => (abs_nonneg _).trans (hγmaj t ht 0))
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hT.le Real.pi_pos.le) (Real.exp_pos _).le
  have hκ₁ : κ ≤ 1 := hMargin.trans (by
    linarith only [mul_nonneg hk (sq_nonneg a),mul_nonneg hb₀ ha,mul_nonneg hc₀ (sq_nonneg a)])
  have hDa : ‖M z.snd‖ ≤ (a / κ) * ‖L G‖ := by rw [L.norm_map]; exact hDnorm
  have hTrace := ordinaryJacobiLabel_trace_le hT hκ hκ₁ hR hKv (add_nonneg hKd hb₀)
    M J Γ B P hJbd hDrift hP hPr z r (L G) hVal hDa hVel hEq
  rw [L.norm_map] at hTrace
  have hPull := hL u
  rw [hLu] at hPull
  obtain ⟨kinematics⟩ := nonempty_physicalJacobiKinematics hPres hwm hwp L hL hJ hAρ
    (η := M z.fst) (dη := M z.snd) (u := u) (by rw [hLu,hVel])
  let Z : OrdinaryJacobiSolution X v ρ b G :=
    ⟨z,hz,M,hM,u,r,hPull,hMu,π,hπ,hMom,hPot,kinematics⟩
  exact ⟨Z,hVal,hDnorm,hTrace,hUniq⟩

set_option maxHeartbeats 14000000 in
/-- The genuine ordinary-source existence, pressure and velocity trace for
a smooth background flow satisfying the original Jacobi coercivity margin. -/
theorem exists_ordinaryJacobiSolution {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hXm : Measurable X)
    (hY : ContDiffOn ℝ ∞ Y U) (hYm : Measurable Y)
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hXY : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift X (flowLift Y y) = y)
    (hunit : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hFw : HasBoundedTimeDerivativesOnSlab T (velocityJacobian X))
    (hIp : HasBoundedTimeDerivativesOnSlab T (inverseFlowJacobian X))
    (hGd : HasBoundedTimeDerivativesOnSlab T (velocityJacobian v ∘ flowLift X))
    (hRbound : HasBoundedTimeDerivativesOnSlab T (massNormalisationCoefficient X ρ))
    (hΓbound : HasBoundedTimeDerivativesOnSlab T (halfMassResidualCoefficient X v ρ))
    {c C Kγ Kv Kd K₀ b₀ c₀ k κ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρ₀ : ∀ a, c ≤ ρ (0,a) ∧ ρ (0,a) ≤ C)
    (hρbd : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), c ≤ ρ y ∧ ρ y ≤ C)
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
    (hQuadratic : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q,q⟫ ≤ k * ‖q‖ ^ 2)
    (G : MassSlabL2 T ρ) :
    let R := ∫ s in 0..T, Bγ s
    let a := (T / Real.pi) * Real.exp (R / 2)
    κ ≤ 1 - k * a ^ 2 - b₀ * a - c₀ * a ^ 2 →
    ∃ Z : OrdinaryJacobiSolution X v ρ b G,
      ‖Z.massScaling Z.displacement.fst‖ ≤ a * ‖Z.massScaling Z.displacement.snd‖ ∧
      ‖Z.massScaling Z.displacement.snd‖ ≤ (a / κ) * ‖G‖ ∧
      ‖trace hT Z.velocityGraph‖ ≤
        2 * (Real.sqrt T / κ * Real.exp R * (1 + T * Kv) * (1 + T * (Kd + b₀)) * ‖G‖) ∧
      ∀ z : Graph T SpatialL2, solvesJacobiLabel X v ρ b (G : SpaceTime → Space) 0 z → z = Z.displacement := by
  have hXs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun a : Space => X (t,a)) :=
    contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun a _ => hSlab ⟨Ioo_subset_Icc_self ht,mem_univ a⟩))
  have hYs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun a : Space => Y (t,a)) :=
    contDiffOn_univ.mp (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun a _ => hUs ⟨ht,mem_univ a⟩))
  have hρs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun a : Space => ρ (t,a)) :=
    contDiffOn_univ.mp (hρ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun a _ => hUs ⟨ht,mem_univ a⟩))
  obtain ⟨f⟩ := exists_flowSpatialFamily hO hU hX hv hmap hflow hSlab hunit hFw hIp hGd
  obtain ⟨m⟩ := exists_massSpatialFamily hO hU hX hv hρ hρpos hmap hflow hSlab hw hRbound hΓbound
  exact exists_ordinaryJacobiSolution_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hXm hYm (hv.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (hρ.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hρm
    hρpos hmap hflow hinit hSlab hUs hXY hYX hXs hYs hρs f m hc hC hρ₀ hρbd hBγ hγmaj
    hKγ hγbd hKv hA hKd hD hK₀ hb₀ hc₀ hk hκ hbm hKbd hb hCb hQuadratic G

end ChaplyginBlowup.Acoustic
