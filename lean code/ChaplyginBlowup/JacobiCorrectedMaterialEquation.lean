import ChaplyginBlowup.JacobiOrdinarySolution

/-! Material differentiation of the corrected velocity for the two sources in (3.40). -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational ChaplyginBlowup.Helmholtz

/-- The gradient complement of the slab operator is the physical mass gradient on each slice. -/
def IsSliceSolenoidalProjection {T : ℝ} (ρ : SpaceTime → ℝ)
    (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) : Prop :=
  ∀ F : MassSlabL2 T ρ, ∃ g : SpaceTime → Space, ∃ hg : MemLp g 2 (slabMassMeasure T ρ),
    hg.toLp g = F - Q F ∧
    ∀ᵐ t ∂timeMeasure T,
      let μ := massMeasure (fun x : Space => ρ (t,x))
      ∃ (hf : MemLp (fun x : Space => F (t,x)) 2 μ) (hp : MemLp (fun x : Space => g (t,x)) 2 μ),
        hp.toLp _ = projection μ (hf.toLp _)

/-- Weak physical material derivative, tested with the mass measure and its continuity residual. -/
def IsWeakMassMaterialDerivative {T : ℝ} (ρ : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z d : MassSlabL2 T ρ) : Prop :=
  ∀ ψ : 𝓓(slabInterior T, Space),
    (∫ y, ⟪z y, materialDerivative v (ψ : SpaceTime → Space) y + relativeMassResidual ρ v y • ψ y⟫
       ∂slabMassMeasure T ρ) = - ∫ y, ⟪d y, ψ y⟫ ∂slabMassMeasure T ρ

private theorem intertwines_mass_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E ≃ₗᵢ[ℝ] F) (A : E →L[ℝ] E) (J : F →L[ℝ] F)
    (h : ∀ x, L (A x) = J (L x)) (x : E) : L (A.adjoint x) = J.adjoint (L x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨w,rfl⟩ := L.surjective y
  rw [L.inner_map_map, adjoint_inner_left, adjoint_inner_left, ← h, L.inner_map_map]

private theorem material_rhs_of_reflection {T : ℝ} (P J B Γ : SlabEndomorphism T)
    (g₀ g₁ z v : TimeL2 T SpatialL2)
    (h : v = P (g₀-J.adjoint (g₁-P g₁)-(J-B) (P g₁)) +
      ((J-Γ) z-(2:ℝ) • P ((J-Γ) z)) + P (B z)) :
    P (g₀-J.adjoint (g₁-P g₁)-(J-B) (z+P g₁)) +
      ((J-Γ-Γ) z-P ((J-Γ-Γ) z)) = v-Γ z := by
  rw [h]
  simp only [sub_apply,map_add,map_sub,two_smul]
  abel

set_option maxHeartbeats 6500000 in
/-- For the velocity of the original Jacobi displacement, (3.40) gives the full physical
material derivative of exactly the remainder used in the time trace preceding (3.74). -/
theorem exists_correctedMaterialEquation_of_displacement {T : ℝ} (hT : 0 < T)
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
    (hA : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ))
    (hb : MemLp (fun y => b y • (1 : Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ))
    (hγb : MemLp (fun y => relativeMassResidual ρ v y / 2) ∞ (slabMassMeasure T ρ))
    (G₀ G₁ : MassSlabL2 T ρ) (w : Graph T SpatialL2)
    (hwk : solvesJacobiLabel X v ρ b G₀ G₁ w) :
    let μ := slabMassMeasure T ρ
    let A := operatorFieldOnL2 μ (hA.toLp (velocityJacobian v))
    let W := operatorFieldOnL2 μ (hb.toLp _)
    let S : ℝ →L[ℝ] Space →L[ℝ] Space := ContinuousLinearMap.lsmul ℝ ℝ
    let R := operatorFieldOnL2 μ ((S.comp_memLp' hγb).toLp _)
    ∃ (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2) (M J : SlabEndomorphism T)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (u : MassSlabL2 T ρ),
      (∀ g : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        L g t a = pullNormalised X ρ g (t,a)) ∧
      ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      L u = M w.snd - J (M w.fst) ∧ IsSliceSolenoidalProjection ρ Q ∧ Q u = u ∧
      let z := u - Q G₁
      let H := (A - R - R) z
      IsWeakMassMaterialDerivative ρ v z
        (Q (G₀ - A.adjoint (G₁ - Q G₁) - (A - W) (z + Q G₁)) + (H - Q H)) := by
  intro μ A W S R
  let γ := relativeMassResidual ρ v
  let interior := Ioo 0 T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet interior := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : interior ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hρm : AEMeasurable ρ (slabVolume T) := (hρ.continuousOn.mono hUs).aemeasurable hSm
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn hO hX hρ.continuousOn hmap).mono hOs).aemeasurable hSm
  have hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono fun z hz => hw z (hOs hz)
  have hγ : ContDiffOn ℝ ∞ γ U := relativeMassResidual_contDiffOn hU hρ hv (fun y hy => (hρpos y hy).ne')
  have hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hρpos y hy).ne'
  have hρt (t : ℝ) (ht : t ∈ Ioo 0 T) : Continuous (fun x : Space => ρ (t,x)) :=
    continuousOn_univ.mp (hρ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => hUs ⟨ht,mem_univ x⟩))
  obtain ⟨L,hL⟩ := exists_normalisedSlabL2Equiv hpres hYm hXY hwm hwp
  obtain ⟨M,J,Γ,P,r,hM,hJ,hΓ,_,_,hP,hSol,hVel,hEq⟩ :=
    exists_jacobiLabelVelocityGraph hT hU hv hρ hρpos hmap hSlab f m
      (fun t ht a => hw _ (hSlab ⟨ht,mem_univ a⟩)) hInv hC₀ hCbd K B hK hB
      (L G₀) (L G₁) (hL G₀) (hL G₁) w hwk
  have hSlice (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    exists_flowMassProjectionAt (Ioo_subset_Icc_self ht) hO hX hY hρ
      (fun a => hOs ⟨ht,mem_univ a⟩) (fun x => hUs ⟨ht,mem_univ x⟩)
      hmap (fun a => hXY _ ⟨ht,mem_univ a⟩) (fun x => hYX _ ⟨ht,mem_univ x⟩)
      (fun x => hρpos _ (hUs ⟨ht,mem_univ x⟩)) (fun a => hw _ (hOs ⟨ht,mem_univ a⟩))
      (hInv t (Ioo_subset_Icc_self ht)) hC₀ (hCbd t (Ioo_subset_Icc_self ht)) f m
  let Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ :=
    L.symm.toLinearIsometry.toContinuousLinearMap.comp (P.comp L.toLinearIsometry.toContinuousLinearMap)
  have hQ (g : MassSlabL2 T ρ) : L (Q g) = P (L g) := L.apply_symm_apply _
  have hQslice : IsSliceSolenoidalProjection ρ Q := by
    intro g
    obtain ⟨k,hk,hrep,hproj⟩ := exists_physical_massGradient hpres hYm hXY hwm hwp hρm
      (fun t ht => ⟨hρt t ht,fun x => hρpos _ (hUs ⟨ht,mem_univ x⟩)⟩)
      (movingVelocityRange f m) P hP hSlice (Lp.memLp g) (L g) (hL g)
    refine ⟨k,hk,L.injective ?_,hproj⟩
    rw [map_sub,hQ]
    have hl := normalisedSlab_rep_toLp hpres hwm hwp L hL hk
    apply Lp.ext
    filter_upwards [hl,hrep] with t ht hr
    apply Lp.ext
    filter_upwards [ht,hr] with a ha he
    exact ha.trans he.symm
  let u := L.symm (M w.snd - J (M w.fst))
  let z := u - Q G₁
  let H := (A - R - R) z
  let F := Q (G₀ - A.adjoint (G₁ - Q G₁) - (A - W) (z + Q G₁)) + (H - Q H)
  have hu : L u = M w.snd - J (M w.fst) := L.apply_symm_apply _
  have hsol : Q u = u := L.injective (by rw [hQ,hu,hSol])
  have hz : L z = (r : Graph T SpatialL2).fst := by
    change L (u - Q G₁) = _
    rw [map_sub,hu,hQ,hVel]
  have hJA (g : MassSlabL2 T ρ) : L (A g) = J (L g) :=
    normalisedSlab_coefficient_apply hpres hwm hwp L hL hA hJ g
  have hBW (g : MassSlabL2 T ρ) : L (W g) = B (L g) :=
    normalisedSlab_coefficient_apply hpres hwm hwp L hL hb hB g
  have hR (g : MassSlabL2 T ρ) : L (R g) = Γ (L g) :=
    normalisedSlab_coefficient_apply hpres hwm hwp L hL (S.comp_memLp' hγb) hΓ g
  let z₀ := (r : Graph T SpatialL2).fst
  have hH : L H = (J-Γ-Γ) z₀ := by
    change L (A z - R z - R z) = J z₀ - Γ z₀ - Γ z₀
    rw [map_sub,map_sub,hJA,hR,hz]
  have hSum : L (z+Q G₁) = z₀+P (L G₁) := by rw [map_add,hz,hQ]
  have hGsum : L ((A-W) (z+Q G₁)) = (J-B) (z₀+P (L G₁)) := by
    change L (A (z+Q G₁)-W (z+Q G₁)) = J _ - B _
    rw [map_sub,hJA,hBW,hSum]
  have hGrad : L (A.adjoint (G₁-Q G₁)) = J.adjoint (L G₁-P (L G₁)) := by
    have hsub := (map_sub L G₁ (Q G₁)).trans (congrArg (fun y => L G₁-y) (hQ G₁))
    exact (intertwines_mass_adjoint L A J hJA (G₁-Q G₁)).trans (congrArg J.adjoint hsub)
  have hInner : L (G₀-A.adjoint (G₁-Q G₁)-(A-W) (z+Q G₁)) =
      L G₀-J.adjoint (L G₁-P (L G₁))-(J-B) (z₀+P (L G₁)) := by
    exact (map_sub L _ _).trans (congrArg₂ (· - ·)
      ((map_sub L _ _).trans (congrArg (fun y => L G₀-y) hGrad)) hGsum)
  have hF : L F = (r : Graph T SpatialL2).snd - Γ (L z) := by
    change L (Q _+(H-Q H)) = _
    have hgradH := (map_sub L H (Q H)).trans (congrArg₂ (· - ·) hH ((hQ H).trans (congrArg P hH)))
    exact ((map_add L _ _).trans (congrArg₂ (· + ·) ((hQ _).trans (congrArg P hInner)) hgradH)).trans
      ((material_rhs_of_reflection P J B Γ (L G₀) (L G₁) z₀ _ hEq).trans
        (congrArg (fun y => (r : Graph T SpatialL2).snd-Γ y) hz.symm))
  let d := L.symm (r : Graph T SpatialL2).snd
  have hd : L d = (r : Graph T SpatialL2).snd := L.apply_symm_apply _
  have hdiff : d - R z = F := L.injective (((map_sub L d (R z)).trans
    (congrArg₂ (· - ·) hd (hR z))).trans hF.symm)
  have hG : ∀ᵐ y ∂μ, d y + (-((γ y / 2) • (1 : Space →L[ℝ] Space))) (z y) +
      (0 : MassSlabL2 T ρ) y = F y := by
    filter_upwards [operatorFieldOnL2_ae μ ((S.comp_memLp' hγb).toLp _) z,
      (S.comp_memLp' hγb).coeFn_toLp, Lp.coeFn_sub d (R z),
      Lp.coeFn_zero (E := Space) (p := 2) (μ := μ)] with y h1 h2 h3 h0
    change (d - R z) y = d y - R z y at h3
    rw [hdiff] at h3
    have hRz : R z y = (γ y / 2) • z y := h1.trans (congrArg (fun C : Space →L[ℝ] Space => C (z y)) h2)
    simp only [neg_apply,smul_apply,one_apply_eq_self,h0,Pi.zero_apply,add_zero]
    rw [h3,hRz,sub_eq_add_neg]
  refine ⟨L,M,J,Q,u,hL,hM,hJ,hu,hQslice,hsol,?_⟩
  change IsWeakMassMaterialDerivative ρ v z F
  have hzr := hL z
  have hdr := hL d
  rw [hz] at hzr
  rw [hd] at hdr
  intro ψ
  have hC (y : SpaceTime) (hy : y ∈ Ioo 0 T ×ˢ (univ : Set Space)) := (hρbd y hy).2
  obtain ⟨hψc,hψs⟩ := halfResidualDerivative_test (hv.mono hUs) (hγ.mono hUs) ψ
  have hψ := memLp_slabMass_of_compactSupport hC ψ.contDiff.continuous ψ.hasCompactSupport
  have hψd := memLp_slabMass_of_compactSupport hC hψc.continuous hψs
  have hWeak := weak_materialEquation_of_normalisedGraph hT hO hU hX hv hρ hγ hmap hflow hMass
    hSlab hUs hw hpres hC (Lp.memLp z) (Lp.memLp d) r hzr hdr ψ
  have he := weakMomentum_of_halfResidual_balance (A := fun y => -((γ y / 2) • (1 : Space →L[ℝ] Space)))
    (d := d) (u := z) (π := 0) (G := F) hG hγb ψ hψ hψd hWeak
  apply he.trans
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero (E := Space) (p := 2) (μ := μ)] with y h0
  change (0 : MassSlabL2 T ρ) y = (0 : Space) at h0
  rw [h0]
  simp [γ]

end ChaplyginBlowup.Acoustic
