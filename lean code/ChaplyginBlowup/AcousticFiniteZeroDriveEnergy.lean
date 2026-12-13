import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.AcousticOrderedFiniteEnergyReadout
import ChaplyginBlowup.AcousticRadialPressureJets

/-! The original zero drive on the finite physical background has zero
energy. The pressure feedback is projected from its actual velocity skew. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 10500000 in
/-- Uniqueness for the zero-drive equation with the original normalized
pressure source, using the same finite-background energy estimate. -/
theorem finite_background_zero_drive_energy {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {T : ℝ} (hT : 0 < T) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
      (Z : AcousticDriveSolution T hT c v 0 0) (B : ℝ → ℝ) (b₀ : ℝ),
    let I := Ioo (0:ℝ) T
    let Ic := Icc (0:ℝ) T
    let τ := timeMeasure T
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    Measurable c → ContDiffOn ℝ 1 c (Ic ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ 1 v (Ic ×ˢ (univ : Set Space)) → ContinuousOn γ (I ×ˢ (univ : Set Space)) →
    (∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t, 0 < c (t,0)) → (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
    (∀ t ∈ Ic, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
    (∀ t ∈ I, ∀ x, v (t,-x) = -v (t,x)) →
    (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
    (∀ t ∈ I, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖velocityJacobian v (t,x)‖ ≤ B ‖x‖ ∧ ‖γ (t,x)‖ ≤ B ‖x‖) →
    Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) → (∀ r ≥ 0, B r ≤ b₀) →
    eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    eLpNorm B 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
    (⨆ t : Ic, Z.state.kineticSliceNorm t)+localEnergy τ Z.state.size ≤ 0 := by
  obtain ⟨δ,C,hδ,_,hEnergy⟩ := weak_ordered_acoustic_zeroTrace_energy_finite_background h₀ h₁ hν hsub
  refine ⟨δ,hδ,?_⟩
  intro T hT c v Z B b₀ I Ic τ ρ γ mc hc hv hγ hSpatial hOrigin hρ hBounds hOdd hDt hDx mB hMono hB hb₀ hEnv hB₄
  letI : MeasurableSpace Unit := ⊤
  letI : MeasurableSingletonClass Unit := ⟨fun _ => trivial⟩
  let U (_ : Unit) := Z.state
  let E (_ : Unit) := Z.energyTrace
  let O (_ : Unit) : Variables ℝ := ⟨0,0,0⟩
  let J (_ : Unit) (z : SpaceTime) := -(velocitySkew v z) (Z.state.q z)
  have hOrd (i : Unit) : (O i).Sobolev τ := by
    refine ⟨aestronglyMeasurable_const,aestronglyMeasurable_const,aestronglyMeasurable_const,?_⟩
    have hz : potentialOf (0 : gradientSpace (volume : Measure Space)) = 0 := by
      let g : gradientSpace (volume : Measure Space) := 0
      exact (unique_potential volume 1 (by simp) g.property).unique (potentialOf_mem g)
        ((homogeneousSpace (volume : Measure Space)).zero_mem)
    filter_upwards [] with t
    refine ⟨0,(Lp.coeFn_zero Space 2 (volume : Measure Space)).symm,?_⟩
    rw [hz]
    exact (Lp.coeFn_zero ℝ 6 (volume : Measure Space)).symm
  have hTime : ∀ᵐ t ∂τ, t ∈ I := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hμ : (volume : Measure ℝ).restrict I ≤ τ :=
    Measure.restrict_mono_set volume Ioo_subset_Ioc_self
  have hμprod : ((volume : Measure ℝ).restrict I).prod volume ≤ τ.prod (volume : Measure Space) :=
    Measure.prod_mono hμ le_rfl
  have hk : familyKinetic U = Z.state.kinetic := by
    funext z
    simp [familyKinetic,componentNorm,U,abs_of_nonneg (Real.sqrt_nonneg _),Variables.kinetic]
  have hLocal : (componentNorm fun i => (U i).size) = Z.state.size := by
    funext z
    simp [componentNorm,U,abs_of_nonneg (Real.sqrt_nonneg _),Variables.size,localEnergySize]
  have hKin : MemLp (familyKinetic U) 2 (τ.prod volume) := by
    rw [hk]
    exact (Z.state_l2.norm).ae_eq (Eventually.of_forall Z.state.kineticPair_norm)
  have hSlice : ∀ᵐ t ∂τ, MemLp (fun x => familyKinetic U (t,x)) 2 (volume : Measure Space) :=
    (l2Slice_ae hKin).mono fun _ ht => (Lp.memLp _).ae_eq ht
  have hρ₀ (t : ℝ) : 0 < ρ t 0 := inv_pos.mpr (hOrigin t)
  have mρ : Measurable (Function.uncurry ρ) := mc.inv
  have hvI := hv.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : (univ : Set Space) ⊆ univ))
  obtain ⟨S,hS,hJ,hSp⟩ := exists_radial_acoustic_pressure_jets_of_contDiffOne isOpen_Ioo τ hTime
    hρ₀ mρ hρ U (fun _ => Z.state_sobolev) hSlice hB hb₀ hvI hγ
    (fun z hz => ⟨(hDx z.1 hz.1 z.2).2.1,(hDx z.1 hz.1 z.2).2.2⟩)
  have hSource (i : Unit) : IsMassSource τ ρ (J i) Z.source := by
    simpa only [Pi.zero_apply,zero_sub,J] using Z.vector_source
  have hPot (i : Unit) : Z.source.potential =ᵐ[τ.prod volume] (S i).potential :=
    IsMassSource.potential_ae_eq hρ₀ (fun t => (mc.comp (measurable_const.prodMk measurable_id)).inv.aemeasurable)
      (fun t => (hρ t).mono fun _ h => h.trans annularDensityThreshold_le_half)
      (hSource i) (hS i).2.2.2.1 Z.source_sobolev.potential_meas (hS i).2.1.potential_meas
  have hScalar : Z.source.p =ᵐ[τ.prod volume] (0 : SpaceTime → ℝ) := by
    filter_upwards [Z.scalar_source] with z hz
    change Z.source.p z = (0:ℝ)
    simpa only [Pi.zero_apply,mul_zero] using hz
  have hP (i : Unit) : WeakBalanceOn I (U i).p
      (fun z => vectorFlux (c z) (v z) ((U i).q z) ((U i).p z)) ((O i).p+(S i).p) := by
    apply Z.mass_equation.source_congr_ae measurableSet_Ioo
    have hInside : ∀ᵐ z ∂((volume : Measure ℝ).restrict I).prod (volume : Measure Space),
        z ∈ I ×ˢ (univ : Set Space) :=
      ae_on_time_cylinder measurableSet_Ioo (ae_restrict_mem (μ := volume) measurableSet_Ioo)
    filter_upwards [ae_mono hμprod hScalar,hInside] with z hz hzI
    change Z.source.p z + 2*γ z*Z.state.p z = 0+(S i).p z
    rw [hz,Pi.zero_apply,(hS i).1]
    have hz' : z ∈ (Prod.fst : SpaceTime → ℝ) ⁻¹' I := hzI.1
    exact congrArg (fun r : ℝ => 0+r) (indicator_of_mem (f := fun z => 2*γ z*Z.state.p z) hz').symm
  have hΨ (i : Unit) : WeakBalanceOn I (U i).potential 0
      (fun z => scalarFlux (c z) (v z) ((U i).q z) ((U i).p z)+((O i).potential+(S i).potential) z) := by
    apply Z.potential_equation.source_congr_ae measurableSet_Ioo
    filter_upwards [ae_mono hμprod (hPot i)] with z hz
    simp only [U,O,Pi.add_apply,Pi.zero_apply,zero_add,hz]
  have hCscale : (1:ℝ≥0∞)+ENNReal.ofReal massEstimateConstant ≤ ENNReal.ofReal acousticCombinedRadialConstant := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one massEstimateConstant_pos.le]
    apply ENNReal.ofReal_le_ofReal
    unfold acousticCombinedRadialConstant
    linarith only [massEstimateConstant_pos]
  have hOrdZero : ordinaryNorm τ (familyKinetic O) ≤ 0 := by
    have h : familyKinetic O = 0 := by funext z; simp [familyKinetic,componentNorm,O,Variables.kinetic]
    simp [h,ordinaryNorm]
  have hBound := hEnergy hT (amp := 2) (rate := 0) (by norm_num) le_rfl U O S E
    (fun _ => Z.state_sobolev) hOrd (fun _ => Z.zero_trace) (fun _ => Z.trace_rep) mc hc hv hSpatial
    hP hΨ hBounds hOdd hDt (fun t ht x => ⟨(hDx t ht x).1,(hDx t ht x).2.1⟩)
    mB hMono hB hEnv hB₄ ⟨b₀,(hB 0).trans (hb₀ 0 le_rfl),fun r hr => hb₀ r hr.le⟩ ?_
    0 ENNReal.zero_ne_top hOrdZero
  · have hObs (t : Ic) : familyKineticSliceNorm U t = Z.state.kineticSliceNorm t := by
      unfold familyKineticSliceNorm Variables.kineticSliceNorm
      simp only [hk]
    simpa only [hLocal,hObs,mul_zero] using hBound
  · intro t ht k hK σ
    have hσ : σ ≤ τ := by
      rw [show τ = (volume : Measure ℝ).restrict (Icc 0 T) from restrict_Ioc_eq_restrict_Icc]
      exact Measure.restrict_mono_set volume (Icc_subset_Icc_right ht.2)
    have hPr : σ.prod volume ≤ τ.prod (volume : Measure Space) := Measure.prod_mono hσ le_rfl
    obtain ⟨P,Q,hparts,hHead,hTail⟩ := mass_projected_family_radial_split σ hρ₀ mρ hρ hK (by norm_num : (0:ℝ) ≤ 2)
      hB hMono (mB.comp measurable_snd.norm) (familyKinetic U) S
      (fun i => extendTime I (J i)) (fun i => sobolev_measure_mono hσ (hS i).2.1)
      (fun i => ((hS i).2.2.1).mono hσ) (fun i => ((hS i).2.2.2.2).mono_measure hPr)
      hJ (fun z => by simpa only [Real.norm_eq_abs] using hSp z)
    refine ⟨P,Q,hparts,?_,?_⟩
    · simpa only [add_zero] using hHead.trans (mul_le_mul_left hCscale _)
    · exact hTail.trans (mul_le_mul_left hCscale _)

end ChaplyginBlowup.Acoustic
