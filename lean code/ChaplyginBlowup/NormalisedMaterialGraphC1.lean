import ChaplyginBlowup.NormalisedTensorC1Test

/-! The genuine Hilbert time derivative follows from the physical weak
equation by first-order tensor testing along the same flow. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem materialTest_contDiffOne_support {T : ℝ} {v : SpaceTime → Space}
    {γ : SpaceTime → ℝ} (hv : ContinuousOn v (slabInterior T))
    (hγ : ContinuousOn γ (slabInterior T)) {ψ : SpaceTime → Space}
    (hψc : ContDiff ℝ 1 ψ) (hψS : tsupport ψ ⊆ slabInterior T) :
    let ψd (z : SpaceTime) := materialDerivative v ψ z+(γ z/2) • ψ z
    Continuous ψd ∧ tsupport ψd ⊆ tsupport ψ := by
  intro ψd
  have hDsupport : tsupport ψd ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra h
    exact hz (by simp only [ψd,materialDerivative,fderiv_of_notMem_tsupport ℝ h,
      image_eq_zero_of_notMem_tsupport h,ContinuousLinearMap.zero_apply,smul_zero,add_zero])
  have hψdc : Continuous ψd := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ (slabInterior T : Set SpaceTime)
    · have hd : ContinuousOn ψd (slabInterior T) :=
        (((hψc.continuous_fderiv one_ne_zero).continuousOn).clm_apply
          (continuous_const.continuousOn.prodMk hv)).add ((hγ.div_const 2).smul hψc.continuous.continuousOn)
      exact (hd z hz).continuousAt ((slabInterior T).isOpen.mem_nhds hz)
    · exact continuousAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hψS (hDsupport h))))
  exact ⟨hψdc,hDsupport⟩

set_option maxHeartbeats 11000000 in
theorem normalisedGraph_of_weak_materialEquation_contDiffOne {T : ℝ} (hT : 0 < T)
    {X Y v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContinuousOn X (slabInterior T)) (hY : ContDiffOn ℝ 1 Y (slabInterior T))
    (hv : ContinuousOn v (slabInterior T)) (hγ : ContinuousOn γ (slabInterior T))
    (hwc : ContinuousOn (lagrangianMass X ρ) (slabInterior T))
    (hM : ContDiffOn ℝ 1 (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) (slabInterior T))
    (hODE : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => X (s,a))
      (v (flowLift X (t,a))) (Icc 0 T) (t:ℝ))
    (hMass : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) (Icc 0 T) (t:ℝ))
    (hXY : ∀ z ∈ (slabInterior T : Set SpaceTime), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ (slabInterior T : Set SpaceTime), flowLift X (flowLift Y y) = y)
    (hw : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ (slabInterior T : Set SpaceTime), ρ y ≤ C)
    {r F : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ)) (hF : MemLp F 2 (slabMassMeasure T ρ))
    (u d : TimeL2 T SpatialL2)
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), u t a = pullNormalised X ρ r (t,a))
    (hd : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), d t a = pullNormalised X ρ F (t,a))
    (hEq : ∀ {ψ : SpaceTime → Space}, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ slabInterior T →
      (∫ y, ⟪r y,materialDerivative v ψ y+(γ y/2) • ψ y⟫ ∂slabMassMeasure T ρ)+
        (∫ y, ⟪F y,ψ y⟫ ∂slabMassMeasure T ρ) = 0) :
    WithLp.toLp 2 (u,d) ∈ H1 (E := SpatialL2) T := by
  apply mem_H1_of_weak_time_test hT u d
  intro χ
  let τ := timeMeasure T
  let _ : IsFiniteMeasure τ := ⟨by simp [τ,timeMeasure,Real.volume_Ioc]⟩
  let e := deriv (χ : ℝ → ℝ)
  let Z := (∫ t, e t • u t ∂τ)+(∫ t, χ t • d t ∂τ)
  change Z = 0
  have he : Continuous e :=
    (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
  have hIntU : Integrable (fun t => e t • u t) τ :=
    ((Lp.memLp u).integrable (by norm_num)).smul_of_top_right
      (he.memLp_of_hasCompactSupport χ.hasCompactSupport.deriv)
  have hIntD : Integrable (fun t => χ t • d t) τ :=
    ((Lp.memLp d).integrable (by norm_num)).smul_of_top_right
      (χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport)
  apply ext_inner_right ℝ
  intro y
  refine (denseRange_spatialTestL2 (K := Space)).induction_on y
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro φ
  obtain ⟨ψ,hψc,hψK,hψS,hψ⟩ :=
    exists_normalisedTensorC1Test hT hX hY hM hODE hMass hXY hYX hw χ φ
  let ψd (z : SpaceTime) := materialDerivative v ψ z+(γ z/2) • ψ z
  obtain ⟨hψdc,hDsupport⟩ := materialTest_contDiffOne_support hv hγ hψc hψS
  have hψm := memLp_slabMass_of_compactSupport hC hψc.continuous hψK
  have hψdm := memLp_slabMass_of_compactSupport hC hψdc
    (hψK.of_isClosed_subset (isClosed_tsupport _) hDsupport)
  let y := spatialTestL2 φ
  let E := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hp : MemLp (fun t => χ t • y) 2 τ := E.lipschitz.comp_memLp E.map_zero
    ((χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport).mono_measure
      Measure.restrict_le_self)
  have hdp : MemLp (fun t => e t • y) 2 τ := E.lipschitz.comp_memLp E.map_zero
    ((he.memLp_of_hasCompactSupport χ.hasCompactSupport.deriv).mono_measure Measure.restrict_le_self)
  let p := hp.toLp _
  let dp := hdp.toLp _
  have hPr : ∀ᵐ t ∂τ, p t = χ t • y := hp.coeFn_toLp
  have hDPr : ∀ᵐ t ∂τ, dp t = e t • y := hdp.coeFn_toLp
  have htI : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
      ae_mono Measure.restrict_le_self (Measure.ae_ne volume T)] with t ht hne
    exact ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩
  have hP : ∀ᵐ t ∂τ, ∀ᵐ a ∂(volume : Measure Space), p t a = pullNormalised X ρ ψ (t,a) := by
    filter_upwards [htI,hPr] with t ht hp'
    filter_upwards [spatialTestL2_ae φ,Lp.coeFn_smul (χ t) y] with a ha hb
    rw [hp',show (χ t • y : SpatialL2) a = χ t • y a from hb,
      show y a = φ a from ha,(hψ (t,a) ⟨ht,mem_univ a⟩).1]
  have hDP : ∀ᵐ t ∂τ, ∀ᵐ a ∂(volume : Measure Space), dp t a = pullNormalised X ρ ψd (t,a) := by
    filter_upwards [htI,hDPr] with t ht hp'
    filter_upwards [spatialTestL2_ae φ,Lp.coeFn_smul (e t) y] with a ha hb
    rw [hp',show (e t • y : SpatialL2) a = e t • y a from hb,
      show y a = φ a from ha,(hψ (t,a) ⟨ht,mem_univ a⟩).2]
  have hSm : MeasurableSet (slabInterior T : Set SpaceTime) := (slabInterior T).isOpen.measurableSet
  have hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) := hwc.aemeasurable hSm
  have hWp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono hw
  have hI := normalised_slices_inner_eq hpres hWm hWp hr hψdm hu hDP
  have hJ := normalised_slices_inner_eq hpres hWm hWp hF hψm hd hP
  have h := hEq hψc hψK hψS
  rw [← hI,← hJ] at h
  let A := (innerSL ℝ (E := SpatialL2)).flip y
  rw [inner_zero_left]
  change A Z = 0
  rw [show Z = (∫ t, e t • u t ∂τ)+(∫ t, χ t • d t ∂τ) from rfl,
    map_add,← A.integral_comp_comm hIntU,← A.integral_comp_comm hIntD]
  rw [L2.inner_def (𝕜 := ℝ) u dp,L2.inner_def (𝕜 := ℝ) d p] at h
  refine (congrArg₂ (· + ·) ?_ ?_).trans h
  · apply integral_congr_ae
    filter_upwards [hDPr] with t ht
    rw [ht]
    change ⟪e t • u t,y⟫_ℝ = ⟪u t,e t • y⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]
  · apply integral_congr_ae
    filter_upwards [hPr] with t ht
    rw [ht]
    change ⟪χ t • d t,y⟫_ℝ = ⟪d t,χ t • y⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]

end ChaplyginBlowup.Acoustic
