import ChaplyginBlowup.JacobiLabelVelocity
import ChaplyginBlowup.JacobiPhysicalOrdinary
import ChaplyginBlowup.PhysicalSolenoidalVelocity

/-! Recovery from the same ordinary-source Jacobi displacement. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational ChaplyginBlowup.Helmholtz

/-- The original Eulerian momentum equation with its physical weak transport pairing. -/
def IsOrdinaryJacobiMomentum {T : ℝ} (v : SpaceTime → Space) (ρ b : SpaceTime → ℝ)
    (G u π : SpaceTime → Space) : Prop :=
  ∀ ψ : 𝓓(slabInterior T, Space),
    (∫ y, ⟪u y, materialDerivative v (ψ : SpaceTime → Space) y + relativeMassResidual ρ v y • ψ y⟫
      ∂slabMassMeasure T ρ) =
    ∫ y, ⟪(velocityJacobian v y - b y • 1) (u y) + π y - G y, ψ y⟫ ∂slabMassMeasure T ρ

/-- The physical pressure forcing in the manuscript's ordinary-source formula. -/
def ordinaryJacobiPressureForcing (v : SpaceTime → Space) (ρ b : SpaceTime → ℝ)
    (G u : SpaceTime → Space) (y : SpaceTime) : Space :=
  G y - (velocityJacobian v y + velocityJacobian v y -
    ((relativeMassResidual ρ v y / 2) • 1 + (relativeMassResidual ρ v y / 2) • 1 + b y • 1)) (u y)

set_option maxHeartbeats 8500000 in
/-- The actual Jacobi displacement yields a single Eulerian velocity that
is mass-solenoidal, satisfies momentum, and has the original pressure formula. -/
theorem exists_ordinaryJacobiMomentum_of_displacement_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hYm : Measurable Y)
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hXs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun a : Space => X (t,a)))
    (hYs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x)))
    (hρs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => ρ (t,x)))
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hXY : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift X (flowLift Y y) = y)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hCbd : ∀ t ∈ Icc 0 T, ∀ a, ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C₀)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {c C : ℝ} (hc : 0 < c) (hρbd : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), c ≤ ρ y ∧ ρ y ≤ C)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (K B : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hB : ActsAsSlabCoefficient B (fun z => b (flowLift X z) • 1))
    (hγb : MemLp (fun y => relativeMassResidual ρ v y / 2) ∞ (slabMassMeasure T ρ))
    (hAb : MemLp (fun y => velocityJacobian v y - (relativeMassResidual ρ v y / 2) • 1 - b y • 1)
      ∞ (slabMassMeasure T ρ))
    (hA₂ : MemLp (fun y => velocityJacobian v y + velocityJacobian v y -
      ((relativeMassResidual ρ v y / 2) • 1 + (relativeMassResidual ρ v y / 2) • 1 + b y • 1))
      ∞ (slabMassMeasure T ρ))
    (G : MassSlabL2 T ρ) (z : Graph T SpatialL2)
    (hz : solvesJacobiLabel X v ρ b (G : SpaceTime → Space) 0 z) :
    ∃ L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2,
      ∃ M J Γ P : SlabEndomorphism T, ∃ r : H1 (E := SpatialL2) T,
        ∃ u : MassSlabL2 T ρ, ∃ π : SpaceTime → Space,
      (∀ q : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        L q t a = pullNormalised X ρ q (t,a)) ∧
      ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ) ∧
      ‖P‖ ≤ 1 ∧ (∀ q : TimeL2 T SpatialL2, ‖q - (2 : ℝ) • P q‖ = ‖q‖) ∧
      L u = (r : Graph T SpatialL2).fst ∧
      (r : Graph T SpatialL2).fst = M z.snd - J (M z.fst) ∧
      (let q := (r : Graph T SpatialL2).fst
       (r : Graph T SpatialL2).snd = P (L G) + ((J - Γ) q - (2 : ℝ) • P ((J - Γ) q)) + P (B q)) ∧
      MemLp π 2 (slabMassMeasure T ρ) ∧ IsMassSolenoidal (T := T) ρ u ∧
      IsOrdinaryJacobiMomentum (T := T) v ρ b G u π ∧
      ∀ᵐ t ∂timeMeasure T,
        let μ := massMeasure (fun x : Space => ρ (t,x))
        let H := ordinaryJacobiPressureForcing v ρ b G u
        ∃ (hH : MemLp (fun x : Space => H (t,x)) 2 μ)
          (hπ : MemLp (fun x : Space => π (t,x)) 2 μ)
          (hρt : Continuous (fun x : Space => ρ (t,x))),
          hπ.toLp (fun x => π (t,x)) = projection μ (hH.toLp (fun x => H (t,x))) ∧
          let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρt
          ∃ β : Potential, (β,hπ.toLp (fun x => π (t,x))) ∈ homogeneousSpace μ := by
  let γ := relativeMassResidual ρ v
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : S ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hρm : AEMeasurable ρ (slabVolume T) := (hρ.continuousOn.mono hUs).aemeasurable hSm
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ.continuousOn hmap).mono hOs).aemeasurable hSm
  have hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono fun z hz => hw z.1 (Ioo_subset_Icc_self hz.1) z.2
  have hγ : ContDiffOn ℝ 1 γ U := relativeMassResidual_contDiffOn_one_of_two hU hρ hv (fun y hy => (hρpos y hy).ne')
  have hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hρpos y hy).ne'
  have hρt (t : ℝ) (ht : t ∈ Ioo 0 T) : Continuous (fun x : Space => ρ (t,x)) :=
    continuousOn_univ.mp (hρ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => hUs ⟨ht,mem_univ x⟩))
  obtain ⟨L,hL⟩ := exists_normalisedSlabL2Equiv hpres hYm hXY hwm hwp
  have hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      (0 : TimeL2 T SpatialL2) t a = Real.sqrt (lagrangianMass X ρ (t,a)) • (0 : SpaceTime → Space) (flowLift X (t,a)) := by
    filter_upwards [Lp.coeFn_zero (E := SpatialL2) (p := 2) (μ := timeMeasure T)] with t ht
    rw [show (0 : TimeL2 T SpatialL2) t = 0 from ht]
    filter_upwards [Lp.coeFn_zero (E := Space) (p := 2) (μ := (volume : Measure Space))] with a ha
    simpa only [Pi.zero_apply,smul_zero] using ha
  obtain ⟨M,J,Γ,P,r,hM,hJ,hΓ,hPn,hPr,hP,hSol,hVel,hEq⟩ :=
    exists_jacobiLabelVelocityGraph_of_contDiffTwo hT hU hv hρ hρpos hmap hSlab f m
      hw hInv hC₀ hCbd K B hK hB (L G) 0 (hL G) hg₁ z hz
  simp only [map_zero,sub_zero] at hVel hEq
  have hSol' : P (r : Graph T SpatialL2).fst = (r : Graph T SpatialL2).fst := by
    rw [hVel,hSol]
  have hSlice (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    exists_flowMassProjectionAt_of_spatial_contDiff (Ioo_subset_Icc_self ht)
      (hXs t ht) (hYs t ht) (hρs t ht) (fun a => hXY _ ⟨ht,mem_univ a⟩) (fun x => hYX _ ⟨ht,mem_univ x⟩)
      (fun x => hρpos _ (hUs ⟨ht,mem_univ x⟩)) (fun a => hw t (Ioo_subset_Icc_self ht) a)
      (hInv t (Ioo_subset_Icc_self ht)) hC₀ (hCbd t (Ioo_subset_Icc_self ht)) f m
  obtain ⟨u,π,hπ,hLu,hπProj,hWeak⟩ := ordinaryJacobiMomentum_of_reflectedGraph_of_contDiffTwo hT hO hU hX hYm
    (hv.of_le (by norm_num)) (hρ.of_le (by norm_num)) hγ.continuousOn
    hρpos hXY hmap hflow hMass hSlab hUs hw hpres (fun y hy => (hρbd y hy).2)
    L hL (movingVelocityRange f m) P J Γ B hP hSlice hJ hΓ hB hγb hAb G r hEq
  have hLuRep := hL u
  rw [hLu] at hLuRep
  have hMu := isMassSolenoidal_of_normalisedProjection hρm
    (fun t ht => ⟨hρt t ht,fun x => hρpos _ (hUs ⟨ht,mem_univ x⟩)⟩)
    (movingVelocityRange f m) P hP hSlice (Lp.memLp u) hLuRep hSol'
  refine ⟨L,M,J,Γ,P,r,u,π,hL,hM,hJ,hΓ,hPn,hPr,hLu,hVel,hEq,hπ,hMu,hWeak,?_⟩
  let H := L.symm (L G - (J + J - (Γ + Γ + B)) (r : Graph T SpatialL2).fst)
  let A (y : SpaceTime) := velocityJacobian v y + velocityJacobian v y -
    ((γ y / 2) • 1 + (γ y / 2) • 1 + b y • 1)
  let Q := operatorFieldOnL2 (slabMassMeasure T ρ) (hA₂.toLp A)
  have hC₂ : ActsAsSlabCoefficient (J + J - (Γ + Γ + B)) (A ∘ flowLift X) :=
    slabCoefficient_sub (slabCoefficient_add hJ hJ)
      (slabCoefficient_add (slabCoefficient_add hΓ hΓ) hB)
  have hH : H = G - Q u := by
    apply L.injective
    rw [map_sub,L.apply_symm_apply,normalisedSlab_coefficient_apply hpres hwm hwp L hL hA₂ hC₂ u,hLu]
  have hHAE : (H : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] ordinaryJacobiPressureForcing v ρ b G u := by
    rw [hH]
    filter_upwards [Lp.coeFn_sub G (Q u),operatorFieldOnL2_ae (slabMassMeasure T ρ) (hA₂.toLp A) u,
      hA₂.coeFn_toLp] with y hsub hQ hA
    change (G - Q u) y = G y - Q u y at hsub
    rw [hsub,hQ,show hA₂.toLp A y = A y from hA]
    rfl
  have hSliceEq : ∀ᵐ t ∂timeMeasure T,
      (fun x : Space => H (t,x)) =ᵐ[massMeasure (fun x : Space => ρ (t,x))]
      fun x => ordinaryJacobiPressureForcing v ρ b G u (t,x) := by
    have hVol : slabVolume T ≪ slabMassMeasure T ρ := withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp_aemeasurable hρm)
      ((ae_restrict_mem hSm).mono fun y hy => (ENNReal.ofReal_pos.mpr (hρpos y (hUs hy))).ne')
    have he := hVol.ae_le hHAE
    rw [slabVolume_eq_prod] at he
    filter_upwards [Measure.ae_ae_of_ae_prod he] with t ht
    exact (withDensity_absolutelyContinuous _ _).ae_le ht
  have hProj : ∀ᵐ t ∂timeMeasure T,
      let μ := massMeasure (fun x : Space => ρ (t,x))
      let F := ordinaryJacobiPressureForcing v ρ b G u
      ∃ (hF : MemLp (fun x : Space => F (t,x)) 2 μ) (hπ : MemLp (fun x : Space => π (t,x)) 2 μ),
        hπ.toLp (fun x => π (t,x)) = projection μ (hF.toLp (fun x => F (t,x))) := by
    filter_upwards [hπProj,hSliceEq] with t ht he
    obtain ⟨hHt,hπt,hpt⟩ := ht
    have hFt := (memLp_congr_ae he).mp hHt
    refine ⟨hFt,hπt,?_⟩
    have heq := MemLp.toLp_congr hHt hFt he
    rwa [heq] at hpt
  have hPot := massGradient_has_potential_slices hc
    (fun t ht => ⟨hρt t ht,fun x => (hρbd _ ⟨ht,mem_univ x⟩).1⟩) hProj
  filter_upwards [hProj,hPot] with t hPrj hPtl
  obtain ⟨hF,hπt,hPe⟩ := hPrj
  obtain ⟨hρt,hπt',β,hβ,_,_⟩ := hPtl
  exact ⟨hF,hπt,hρt,hPe,β,hβ⟩

set_option maxHeartbeats 5000000 in
theorem exists_ordinaryJacobiMomentum_of_displacement {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiffOn ℝ ∞ Y U) (hYm : Measurable Y)
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hXY : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift X (flowLift Y y) = y)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hCbd : ∀ t ∈ Icc 0 T, ∀ a, ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C₀)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {c C : ℝ} (hc : 0 < c) (hρbd : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), c ≤ ρ y ∧ ρ y ≤ C)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (K B : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hB : ActsAsSlabCoefficient B (fun z => b (flowLift X z) • 1))
    (hγb : MemLp (fun y => relativeMassResidual ρ v y / 2) ∞ (slabMassMeasure T ρ))
    (hAb : MemLp (fun y => velocityJacobian v y - (relativeMassResidual ρ v y / 2) • 1 - b y • 1)
      ∞ (slabMassMeasure T ρ))
    (hA₂ : MemLp (fun y => velocityJacobian v y + velocityJacobian v y -
      ((relativeMassResidual ρ v y / 2) • 1 + (relativeMassResidual ρ v y / 2) • 1 + b y • 1))
      ∞ (slabMassMeasure T ρ))
    (G : MassSlabL2 T ρ) (z : Graph T SpatialL2)
    (hz : solvesJacobiLabel X v ρ b (G : SpaceTime → Space) 0 z) :
    ∃ L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2,
      ∃ M J Γ P : SlabEndomorphism T, ∃ r : H1 (E := SpatialL2) T,
        ∃ u : MassSlabL2 T ρ, ∃ π : SpaceTime → Space,
      (∀ q : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        L q t a = pullNormalised X ρ q (t,a)) ∧
      ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ) ∧
      ‖P‖ ≤ 1 ∧ (∀ q : TimeL2 T SpatialL2, ‖q - (2 : ℝ) • P q‖ = ‖q‖) ∧
      L u = (r : Graph T SpatialL2).fst ∧
      (r : Graph T SpatialL2).fst = M z.snd - J (M z.fst) ∧
      (let q := (r : Graph T SpatialL2).fst
       (r : Graph T SpatialL2).snd = P (L G) + ((J - Γ) q - (2 : ℝ) • P ((J - Γ) q)) + P (B q)) ∧
      MemLp π 2 (slabMassMeasure T ρ) ∧ IsMassSolenoidal (T := T) ρ u ∧
      IsOrdinaryJacobiMomentum (T := T) v ρ b G u π ∧
      ∀ᵐ t ∂timeMeasure T,
        let μ := massMeasure (fun x : Space => ρ (t,x))
        let H := ordinaryJacobiPressureForcing v ρ b G u
        ∃ (hH : MemLp (fun x : Space => H (t,x)) 2 μ)
          (hπ : MemLp (fun x : Space => π (t,x)) 2 μ)
          (hρt : Continuous (fun x : Space => ρ (t,x))),
          hπ.toLp (fun x => π (t,x)) = projection μ (hH.toLp (fun x => H (t,x))) ∧
          let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρt
          ∃ β : Potential, (β,hπ.toLp (fun x => π (t,x))) ∈ homogeneousSpace μ := by
  have hXs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun a : Space => X (t,a)) :=
    contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun a _ => hSlab ⟨Ioo_subset_Icc_self ht,mem_univ a⟩))
  have hYs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun x : Space => Y (t,x)) :=
    contDiffOn_univ.mp (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hUs ⟨ht,mem_univ x⟩))
  have hρs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun x : Space => ρ (t,x)) :=
    contDiffOn_univ.mp (hρ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hUs ⟨ht,mem_univ x⟩))
  exact exists_ordinaryJacobiMomentum_of_displacement_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hYm
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hXs hYs hρs hρpos
    hmap hflow hSlab hUs hXY hYX (fun t ht a => hw _ (hSlab ⟨ht,mem_univ a⟩)) hInv hC₀ hCbd hpres hc hρbd f m K B hK hB hγb hAb hA₂ G z hz

end ChaplyginBlowup.Acoustic
