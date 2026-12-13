import ChaplyginBlowup.L2PointwiseTimeGraph
import ChaplyginBlowup.TimeTraceSupport
import ChaplyginBlowup.TimeZeroEndpoint
import ChaplyginBlowup.TimeInnerParts
import ChaplyginBlowup.LagrangianNormalisedInverse
import ChaplyginBlowup.JacobiLabelForms
import ChaplyginBlowup.SlabMassCompactSupport

/-! The genuine time graph in labels yields the Eulerian weak material equation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Compact tests strictly inside the physical time slab. -/
def slabInterior (T : ℝ) : TopologicalSpace.Opens SpaceTime :=
  ⟨Ioo 0 T ×ˢ (univ : Set Space), isOpen_Ioo.prod isOpen_univ⟩

def pullNormalised (X : SpaceTime → Space) (ρ : SpaceTime → ℝ)
    (f : SpaceTime → Space) (z : SpaceTime) :=
  Real.sqrt (lagrangianMass X ρ z) • f (flowLift X z)

private theorem halfResidualDerivative_support {O : TopologicalSpace.Opens SpaceTime}
    (v : SpaceTime → Space) (γ : SpaceTime → ℝ) (ψ : 𝓓(O,Space)) :
    let f (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y
    tsupport f ⊆ tsupport (ψ : SpaceTime → Space) := by
  intro f
  have hF : Function.support f ⊆ tsupport (ψ : SpaceTime → Space) := by
    intro y hy
    by_contra h
    have hA : fderiv ℝ (ψ : SpaceTime → Space) y = 0 := by
      by_contra he
      exact h (support_fderiv_subset ℝ (f := (ψ : SpaceTime → Space)) he)
    have hz : ψ y = 0 := by
      by_contra hψ
      exact h (subset_closure hψ)
    exact hy (by simp only [f,materialDerivative,hA,hz,zero_apply,smul_zero,add_zero])
  exact closure_minimal hF (isClosed_tsupport _)

/-- The half-residual material derivative preserves the compact test support. -/
theorem halfResidualDerivative_test {O : TopologicalSpace.Opens SpaceTime} {v : SpaceTime → Space}
    {γ : SpaceTime → ℝ} (hv : ContDiffOn ℝ ∞ v O) (hγ : ContDiffOn ℝ ∞ γ O) (ψ : 𝓓(O, Space)) :
    let f (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  intro f
  have hK := halfResidualDerivative_support v γ ψ
  have hCont : ContDiffOn ℝ ∞ f O :=
    (materialDerivative_contDiffOn O.isOpen hv ψ.contDiff.contDiffOn).add
      ((hγ.div_const 2).smul ψ.contDiff.contDiffOn)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport f) hK⟩
  intro y
  by_cases hy : y ∈ (O : Set SpaceTime)
  · exact hCont.contDiffAt (O.isOpen.mem_nhds hy)
  · have h : y ∉ tsupport (ψ : SpaceTime → Space) := fun h => hy (ψ.tsupport_subset h)
    apply (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (ψ : SpaceTime → Space)).isOpen_compl.mem_nhds h] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun hf => hz (hK hf))

/-- The half-residual material derivative preserves the compact test support. -/
theorem halfResidualDerivative_test_continuous {O : TopologicalSpace.Opens SpaceTime} {v : SpaceTime → Space}
    {γ : SpaceTime → ℝ} (hv : ContinuousOn v O) (hγ : ContinuousOn γ O) (ψ : 𝓓(O, Space)) :
    let f (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y
    Continuous f ∧ HasCompactSupport f := by
  intro f
  have hK := halfResidualDerivative_support v γ ψ
  have hD : ContinuousOn (fderiv ℝ (ψ : SpaceTime → Space)) O :=
    (ψ.contDiff.continuous_fderiv (by simp)).continuousOn
  have hCont : ContinuousOn f O :=
    (hD.clm_apply (continuousOn_const.prodMk hv)).add
      ((hγ.div_const 2).smul ψ.contDiff.continuous.continuousOn)
  refine ⟨continuous_iff_continuousAt.mpr ?_,ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport f) hK⟩
  intro y
  by_cases hy : y ∈ (O : Set SpaceTime)
  · exact hCont.continuousAt (O.isOpen.mem_nhds hy)
  · have h : y ∉ tsupport (ψ : SpaceTime → Space) := fun h => hy (ψ.tsupport_subset h)
    have hzero : ContinuousAt (fun _ : SpaceTime => (0 : Space)) y := continuousAt_const
    apply hzero.congr
    filter_upwards [(isClosed_tsupport (ψ : SpaceTime → Space)).isOpen_compl.mem_nhds h] with z hz
    exact (image_eq_zero_of_notMem_tsupport (fun hf => hz (hK hf))).symm

theorem normalised_slices_inner_eq {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    {r s : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ))
    (hs : MemLp s 2 (slabMassMeasure T ρ)) {a b : TimeL2 T SpatialL2}
    (ha : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), a t x = pullNormalised X ρ r (t,x))
    (hb : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), b t x = pullNormalised X ρ s (t,x)) :
    ⟪a,b⟫ = ∫ y, ⟪r y,s y⟫ ∂slabMassMeasure T ρ := by
  have hI := integrable_inner_of_memLp (sqrtMassVelocity_energy hpres hwm hwp hr).1
    (sqrtMassVelocity_energy hpres hwm hwp hs).1
  rw [slabVolume_eq_prod] at hI
  rw [normalisedFields_inner_eq hpres hwm (hwp.mono fun _ h => h.le) hr hs, slabVolume_eq_prod,
    integral_prod _ hI]
  exact (labelPairing_eq_inner ha hb).symm

set_option maxHeartbeats 1500000 in
private theorem normalisedPhysicalTest_mem_H10 {T : ℝ} (hT : 0 < T)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} (ψ : 𝓓(slabInterior T, Space)) (p : H1 (E := SpatialL2) T)
    (hp : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (p : Graph T SpatialL2).fst t x = pullNormalised X ρ ψ (t,x)) :
    (p : Graph T SpatialL2) ∈ H10 (E := SpatialL2) T := by
  let K := Prod.fst '' tsupport (ψ : SpaceTime → Space)
  have hK : IsCompact K := ψ.hasCompactSupport.image continuous_fst
  have hKt : K ⊆ Ioo 0 T := by
    rintro _ ⟨y,hy,rfl⟩
    exact (ψ.tsupport_subset hy).1
  have hZero : ∀ᵐ t ∂timeMeasure T, t ∉ K → (p : Graph T SpatialL2).fst t = 0 := by
    filter_upwards [hp] with t ht htK
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [ht] with x hx
    have hz : ψ (flowLift X (t,x)) = 0 := by
      by_contra he
      exact htK ⟨flowLift X (t,x),subset_closure he,rfl⟩
    rw [hx]
    simp only [pullNormalised,hz,smul_zero,Pi.zero_apply]
  have h₀ : (0 : ℝ) ∉ K := fun h => lt_irrefl _ (hKt h).1
  have h₁ : T ∉ K := fun h => lt_irrefl _ (hKt h).2
  exact H1_mem_H10_of_trace_zero hT p
    (timeTrace_zero_off_closed hT p hK.isClosed hZero (leftEndpoint hT.le) h₀)
    (timeTrace_zero_off_closed hT p hK.isClosed hZero (rightEndpoint hT.le) h₁)

set_option maxHeartbeats 5500000 in
/-- An interior physical test gives its true compact-time graph in labels. -/
theorem exists_normalisedPhysicalTestGraph_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 1 v U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hγ : ContinuousOn γ U) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ y ≤ C)
    (ψ : 𝓓(slabInterior T, Space)) :
    let ψd (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y
    MemLp (ψ : SpaceTime → Space) 2 (slabMassMeasure T ρ) ∧
    MemLp ψd 2 (slabMassMeasure T ρ) ∧
    ∃ p : H10 (E := SpatialL2) T,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (p : Graph T SpatialL2).fst t x = pullNormalised X ρ ψ (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (p : Graph T SpatialL2).snd t x = pullNormalised X ρ ψd (t,x)) := by
  let ψd (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set Space)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O := fun y hy => hSlab ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hWc : ContinuousOn (lagrangianMass X ρ) O :=
    lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ.continuousOn hmap
  have hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    (hWc.mono hOs).aemeasurable hSm
  have hWa : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y :=
    (ae_restrict_mem hSm).mono fun y hy => hw y.1 (Ioo_subset_Icc_self hy.1) y.2
  obtain ⟨hψdc,hψds⟩ := halfResidualDerivative_test_continuous (hv.continuousOn.mono hUs) (hγ.mono hUs) ψ
  have hψ := memLp_slabMass_of_compactSupport hC ψ.contDiff.continuous ψ.hasCompactSupport
  have hψd := memLp_slabMass_of_compactSupport hC hψdc hψds
  have hLm {a : SpaceTime → Space} (ha : MemLp a 2 (slabMassMeasure T ρ)) :
      MemLp (pullNormalised X ρ a) 2 ((timeMeasure T).prod (volume : Measure Space)) :=
    (slabVolume_eq_prod T) ▸ (sqrtMassVelocity_energy hpres hWm hWa ha).1
  have hLc {a : SpaceTime → Space} (ha : Continuous a) (x : Space) :
      ContinuousOn (fun t => pullNormalised X ρ a (t,x)) (Icc 0 T) := by
    have hg : ContinuousOn (pullNormalised X ρ a) O :=
      (Real.continuous_sqrt.comp_continuousOn hWc).smul
        (ha.comp_continuousOn (continuous_fst.continuousOn.prodMk hX.continuousOn))
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hSlab ⟨ht,mem_univ x⟩)
  obtain ⟨p,hp₀,hp₁⟩ := exists_l2Slice_H1_of_pointwise_time_derivative hT (hLm hψ) (hLm hψd)
    (hLc ψ.contDiff.continuous) (hLc hψdc)
    (fun x t ht => sqrtMassVelocity_hasDerivAt_of_contDiffTwo hO hU hX hv hρ hmap hflow hMass (ψ.contDiff.of_le (by simp)).contDiffOn
      (hOs ⟨ht,mem_univ x⟩) (hw t (Ioo_subset_Icc_self ht) x))
  have hp₀' : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (p : Graph T SpatialL2).fst t x = pullNormalised X ρ ψ (t,x) := by
    filter_upwards [hp₀,l2Slice_ae (hLm hψ)] with t ht ha
    exact ht ▸ ha
  have hp₁' : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (p : Graph T SpatialL2).snd t x = pullNormalised X ρ ψd (t,x) := by
    filter_upwards [hp₁,l2Slice_ae (hLm hψd)] with t ht ha
    exact ht ▸ ha
  have h10 := normalisedPhysicalTest_mem_H10 hT ψ p hp₀'
  exact ⟨hψ,hψd,⟨(p : Graph T SpatialL2),h10⟩,hp₀',hp₁'⟩

theorem exists_normalisedPhysicalTestGraph {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hγ : ContDiffOn ℝ ∞ γ U) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ y ≤ C)
    (ψ : 𝓓(slabInterior T, Space)) :
    let ψd (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y
    MemLp (ψ : SpaceTime → Space) 2 (slabMassMeasure T ρ) ∧
    MemLp ψd 2 (slabMassMeasure T ρ) ∧
    ∃ p : H10 (E := SpatialL2) T,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (p : Graph T SpatialL2).fst t x = pullNormalised X ρ ψ (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (p : Graph T SpatialL2).snd t x = pullNormalised X ρ ψd (t,x)) :=
  exists_normalisedPhysicalTestGraph_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) (hρ.of_le (by simp)) hγ.continuousOn hmap hflow hMass hSlab hUs (fun t ht a => hw _ (hSlab ⟨ht,mem_univ a⟩)) hpres hC ψ

set_option maxHeartbeats 8000000 in
/-- The actual Bochner time derivative of the normalised pullback is
equivalent to the interior weak derivative with the half-residual term. -/
theorem weak_materialEquation_of_normalisedGraph_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 1 v U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hγ : ContinuousOn γ U) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ y ≤ C)
    {r F : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ)) (hF : MemLp F 2 (slabMassMeasure T ρ))
    (w : H1 (E := SpatialL2) T)
    (hwr : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (w : Graph T SpatialL2).fst t x = pullNormalised X ρ r (t,x))
    (hwF : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (w : Graph T SpatialL2).snd t x = pullNormalised X ρ F (t,x))
    (ψ : 𝓓(slabInterior T, Space)) :
    (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y⟫
      ∂slabMassMeasure T ρ) + (∫ y, ⟪F y,ψ y⟫ ∂slabMassMeasure T ρ) = 0 := by
  let ψd (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set Space)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O := fun y hy => hSlab ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hWc : ContinuousOn (lagrangianMass X ρ) O :=
    lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ.continuousOn hmap
  have hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    (hWc.mono hOs).aemeasurable hSm
  have hWa : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y :=
    (ae_restrict_mem hSm).mono fun y hy => hw y.1 (Ioo_subset_Icc_self hy.1) y.2
  obtain ⟨hψ,hψd,p,hp,hpd⟩ :=
    exists_normalisedPhysicalTestGraph_of_contDiffTwo hT hO hU hX hv hρ hγ hmap hflow hMass hSlab hUs hw hpres hC ψ
  have h := H1_inner_time_parts hT w (H10InH1 T p)
  obtain ⟨h₀,h₁⟩ := H10_trace_endpoints hT p
  simp only [h₀,h₁,inner_zero_right,sub_zero] at h
  have hg₁ : ⟪(w : Graph T SpatialL2).snd,(p : Graph T SpatialL2).fst⟫ =
      ∫ y, ⟪F y,ψ y⟫ ∂slabMassMeasure T ρ :=
    normalised_slices_inner_eq hpres hWm hWa hF hψ hwF hp
  have hg₀ : ⟪(w : Graph T SpatialL2).fst,(p : Graph T SpatialL2).snd⟫ =
      ∫ y, ⟪r y,ψd y⟫ ∂slabMassMeasure T ρ :=
    normalised_slices_inner_eq hpres hWm hWa hr hψd hwr hpd
  change ⟪(w : Graph T SpatialL2).snd,(p : Graph T SpatialL2).fst⟫ +
    ⟪(w : Graph T SpatialL2).fst,(p : Graph T SpatialL2).snd⟫ = 0 at h
  rw [hg₁,hg₀,add_comm] at h
  exact h

theorem weak_materialEquation_of_normalisedGraph {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hγ : ContDiffOn ℝ ∞ γ U) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ y ≤ C)
    {r F : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ)) (hF : MemLp F 2 (slabMassMeasure T ρ))
    (w : H1 (E := SpatialL2) T)
    (hwr : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (w : Graph T SpatialL2).fst t x = pullNormalised X ρ r (t,x))
    (hwF : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (w : Graph T SpatialL2).snd t x = pullNormalised X ρ F (t,x))
    (ψ : 𝓓(slabInterior T, Space)) :
    (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y⟫
      ∂slabMassMeasure T ρ) + (∫ y, ⟪F y,ψ y⟫ ∂slabMassMeasure T ρ) = 0 :=
  weak_materialEquation_of_normalisedGraph_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) (hρ.of_le (by simp)) hγ.continuousOn hmap hflow hMass hSlab hUs (fun t ht a => hw _ (hSlab ⟨ht,mem_univ a⟩)) hpres hC hr hF w hwr hwF ψ

end ChaplyginBlowup.Acoustic
