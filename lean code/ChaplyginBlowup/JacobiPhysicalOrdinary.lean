import ChaplyginBlowup.PhysicalOrdinaryMomentum
import ChaplyginBlowup.TimeVelocityReflection
import ChaplyginBlowup.NormalisedMaterialEquation

/-! The ordinary-source velocity and pressure carried by the same Jacobi time graph. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational ChaplyginBlowup.Helmholtz

set_option maxHeartbeats 7000000 in
/-- A reflected Jacobi velocity graph yields the original Eulerian weak
equation with its spatial pressure gradient. -/
theorem ordinaryJacobiMomentum_of_reflectedGraph_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ γ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hY : Measurable Y) (hv : ContDiffOn ℝ 1 v U)
    (hρ : ContDiffOn ℝ 1 ρ U) (hγ : ContinuousOn γ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y)
    (hInv : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ y ≤ C)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : ℝ → E →L[ℝ] SpatialL2) (P J Γ B : SlabEndomorphism T)
    (hP : ∀ f : TimeL2 T SpatialL2, (P f : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => gramProjection (W t) (f t))
    (hSlice : ∀ t ∈ Ioo 0 T,
      let μ := massMeasure (fun x : Space => ρ (t,x))
      ∃ Lₜ : Fields μ ≃ₗᵢ[ℝ] SpatialL2,
        (∀ (f : Space → Space) (hf : MemLp f 2 μ), ∀ᵐ a ∂(volume : Measure Space),
          Lₜ (hf.toLp f) a = Real.sqrt (lagrangianMass X ρ (t,a)) • f (X (t,a))) ∧
        ∀ f : Fields μ, gramProjection (W t) (Lₜ f) = Lₜ (f - projection μ f))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hΓ : ActsAsSlabCoefficient Γ (fun z => (γ (flowLift X z) / 2) • 1))
    (hB : ActsAsSlabCoefficient B (fun z => b (flowLift X z) • 1))
    (hγb : MemLp (fun y => γ y / 2) ∞ (slabMassMeasure T ρ))
    (hAb : MemLp (fun y => velocityJacobian v y - (γ y / 2) • 1 - b y • 1) ∞ (slabMassMeasure T ρ))
    (G : MassSlabL2 T ρ) (r : H1 (E := SpatialL2) T)
    (hEq : let u := (r : Graph T SpatialL2).fst
      (r : Graph T SpatialL2).snd =
        P (L G) + ((J - Γ) u - (2 : ℝ) • P ((J - Γ) u)) + P (B u)) :
    let H := L.symm (L G - (J + J - (Γ + Γ + B)) (r : Graph T SpatialL2).fst)
    ∃ u : MassSlabL2 T ρ, ∃ π : SpaceTime → Space, MemLp π 2 (slabMassMeasure T ρ) ∧
      L u = (r : Graph T SpatialL2).fst ∧
      (∀ᵐ t ∂timeMeasure T,
        let μ := massMeasure (fun x : Space => ρ (t,x))
        ∃ (hH : MemLp (fun x : Space => H (t,x)) 2 μ)
          (hπ : MemLp (fun x : Space => π (t,x)) 2 μ),
          hπ.toLp (fun x => π (t,x)) = projection μ (hH.toLp (fun x => H (t,x)))) ∧
      ∀ ψ : 𝓓(slabInterior T, Space),
        (∫ y, ⟪u y,materialDerivative v (ψ : SpaceTime → Space) y + γ y • ψ y⟫ ∂slabMassMeasure T ρ) =
          ∫ y, ⟪(velocityJacobian v y - b y • 1) (u y) + π y - G y,ψ y⟫ ∂slabMassMeasure T ρ := by
  intro H
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : S ⊆ O := fun y hy => hSlab ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ.continuousOn hmap).mono hOs).aemeasurable hSm
  have hwp : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y :=
    (ae_restrict_mem hSm).mono fun y hy => hw y.1 (Ioo_subset_Icc_self hy.1) y.2
  have hρm : AEMeasurable ρ (slabVolume T) := (hρ.continuousOn.mono hUs).aemeasurable hSm
  have hρt (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Continuous (fun x : Space => ρ (t,x)) ∧ ∀ x, 0 < ρ (t,x) :=
    ⟨continuousOn_univ.mp (hρ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => hUs ⟨ht,mem_univ x⟩)), fun x => hρpos _ (hUs ⟨ht,mem_univ x⟩)⟩
  let u₀ := (r : Graph T SpatialL2).fst
  let d₀ := (r : Graph T SpatialL2).snd
  let u := L.symm u₀
  let d := L.symm d₀
  have hLu : L u = u₀ := L.apply_symm_apply _
  have hLd : L d = d₀ := L.apply_symm_apply _
  obtain ⟨π,hπ,hπRep,hπProj⟩ := exists_physical_massGradient hpres hY hInv hwm hwp hρm hρt W P hP hSlice
    (Lp.memLp H) (L H) (hL H)
  let q := hπ.toLp π
  have hLπ : L q = L H - P (L H) := by
    have hq := normalisedSlab_rep_toLp hpres hwm hwp L hL hπ
    apply Lp.ext
    filter_upwards [hq,hπRep] with t ht hp
    apply Lp.ext
    filter_upwards [ht,hp] with a ha he
    exact ha.trans he.symm
  have hBalance : L d + (J - Γ - B) (L u) + L q = L G := by
    rw [hLd,hLu,hLπ]
    change d₀ + (J - Γ - B) u₀ +
      (L (L.symm (L G - (J + J - (Γ + Γ + B)) u₀)) -
        P (L (L.symm (L G - (J + J - (Γ + Γ + B)) u₀)))) = L G
    rw [L.apply_symm_apply]
    exact ordinaryMomentum_of_reflectedGraph P J Γ B u₀ d₀ (L G) hEq
  have hMomentum := physicalMomentum_of_normalised_balance hpres hwm hwp L hL hAb
    (slabCoefficient_sub (slabCoefficient_sub hJ hΓ) hB) hBalance
  have huRep := hL u
  have hdRep := hL d
  rw [hLu] at huRep
  rw [hLd] at hdRep
  refine ⟨u,π,hπ,hLu,hπProj,?_⟩
  intro ψ
  obtain ⟨hψc,hψs⟩ := halfResidualDerivative_test_continuous (hv.continuousOn.mono hUs) (hγ.mono hUs) ψ
  have hψ := memLp_slabMass_of_compactSupport hC ψ.contDiff.continuous ψ.hasCompactSupport
  have hψd := memLp_slabMass_of_compactSupport hC hψc hψs
  have hWeak := weak_materialEquation_of_normalisedGraph_of_contDiffTwo hT hO hU hX hv hρ hγ hmap hflow hMass hSlab hUs hw
    hpres hC (Lp.memLp u) (Lp.memLp d) r huRep hdRep ψ
  have he := weakMomentum_of_halfResidual_balance hMomentum hγb ψ hψ hψd hWeak
  rw [he]
  apply integral_congr_ae
  filter_upwards [hπ.coeFn_toLp] with y hy
  change q y = π y at hy
  rw [hy]
  have hCoeff : velocityJacobian v y - (γ y / 2) • 1 - b y • 1 + (γ y / 2) • 1 =
      velocityJacobian v y - b y • 1 := by abel
  rw [hCoeff]

theorem ordinaryJacobiMomentum_of_reflectedGraph {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ γ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hY : Measurable Y) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hγ : ContDiffOn ℝ ∞ γ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y)
    (hInv : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ y ≤ C)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : ℝ → E →L[ℝ] SpatialL2) (P J Γ B : SlabEndomorphism T)
    (hP : ∀ f : TimeL2 T SpatialL2, (P f : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => gramProjection (W t) (f t))
    (hSlice : ∀ t ∈ Ioo 0 T,
      let μ := massMeasure (fun x : Space => ρ (t,x))
      ∃ Lₜ : Fields μ ≃ₗᵢ[ℝ] SpatialL2,
        (∀ (f : Space → Space) (hf : MemLp f 2 μ), ∀ᵐ a ∂(volume : Measure Space),
          Lₜ (hf.toLp f) a = Real.sqrt (lagrangianMass X ρ (t,a)) • f (X (t,a))) ∧
        ∀ f : Fields μ, gramProjection (W t) (Lₜ f) = Lₜ (f - projection μ f))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hΓ : ActsAsSlabCoefficient Γ (fun z => (γ (flowLift X z) / 2) • 1))
    (hB : ActsAsSlabCoefficient B (fun z => b (flowLift X z) • 1))
    (hγb : MemLp (fun y => γ y / 2) ∞ (slabMassMeasure T ρ))
    (hAb : MemLp (fun y => velocityJacobian v y - (γ y / 2) • 1 - b y • 1) ∞ (slabMassMeasure T ρ))
    (G : MassSlabL2 T ρ) (r : H1 (E := SpatialL2) T)
    (hEq : let u := (r : Graph T SpatialL2).fst
      (r : Graph T SpatialL2).snd =
        P (L G) + ((J - Γ) u - (2 : ℝ) • P ((J - Γ) u)) + P (B u)) :
    let H := L.symm (L G - (J + J - (Γ + Γ + B)) (r : Graph T SpatialL2).fst)
    ∃ u : MassSlabL2 T ρ, ∃ π : SpaceTime → Space, MemLp π 2 (slabMassMeasure T ρ) ∧
      L u = (r : Graph T SpatialL2).fst ∧
      (∀ᵐ t ∂timeMeasure T,
        let μ := massMeasure (fun x : Space => ρ (t,x))
        ∃ (hH : MemLp (fun x : Space => H (t,x)) 2 μ)
          (hπ : MemLp (fun x : Space => π (t,x)) 2 μ),
          hπ.toLp (fun x => π (t,x)) = projection μ (hH.toLp (fun x => H (t,x)))) ∧
      ∀ ψ : 𝓓(slabInterior T, Space),
        (∫ y, ⟪u y,materialDerivative v (ψ : SpaceTime → Space) y + γ y • ψ y⟫ ∂slabMassMeasure T ρ) =
          ∫ y, ⟪(velocityJacobian v y - b y • 1) (u y) + π y - G y,ψ y⟫ ∂slabMassMeasure T ρ :=
  ordinaryJacobiMomentum_of_reflectedGraph_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hY (hv.of_le (by simp)) (hρ.of_le (by simp)) hγ.continuousOn hρpos hInv hmap hflow hMass
    hSlab hUs (fun t ht a => hw _ (hSlab ⟨ht,mem_univ a⟩)) hpres hC L hL W P J Γ B hP hSlice hJ hΓ hB hγb hAb G r hEq

end ChaplyginBlowup.Acoustic
