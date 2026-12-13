import ChaplyginBlowup.AcousticDensitySlabCoefficients

/-! Construct only the finite density coefficients needed in the pressure
step. Order `n+3` of the background gives bounded density derivatives through
`n+1` and spatial Lipschitz bounds through `n`; no global all-order Sobolev
family is assumed. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxHeartbeats 10000000 in
private theorem measurable_spatialOrderedDerivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {A : SpaceTime → E} (hA : Measurable A)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Space => A (t,x))) (l : List Space) :
    Measurable (fun z : SpaceTime => orderedDerivative l (fun x => A (z.1,x)) z.2) := by
  induction l with
  | nil => exact hA
  | cons e l ih =>
    let F (z : SpaceTime) := orderedDerivative l (fun x => A (z.1,x)) z.2
    let Q (n : ℕ) (z : SpaceTime) := (differenceStep n)⁻¹ •
      (F (z.1,(differenceStep n) • e+z.2)-F z)
    have hQ (n : ℕ) : Measurable (Q n) := by
      have hShift : Continuous (fun z : SpaceTime => (z.1,(differenceStep n) • e+z.2)) :=
        continuous_fst.prodMk (continuous_const.add continuous_snd)
      exact measurable_const.smul ((ih.comp hShift.measurable).sub ih)
    refine measurable_of_tendsto_metrizable hQ (tendsto_pi_nhds.2 ?_)
    rintro ⟨t,x⟩
    have hFt : ContDiff ℝ ∞ (fun y : Space => F (t,y)) := contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ l (hSmooth t).contDiffOn)
    have hi : HasDerivAt (fun h : ℝ => h • e+x) e 0 := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const e).add_const x)
    have hDiff : DifferentiableAt ℝ (fun y : Space => F (t,y)) ((0:ℝ) • e+x) :=
      hFt.differentiable (by simp) _
    have hF := hDiff.hasFDerivAt.comp_hasDerivAt (0:ℝ) hi
    have hLim : Tendsto (fun h : ℝ => h⁻¹ • (F (t,h • e+x)-F (t,x))) (𝓝[≠] (0:ℝ))
        (𝓝 (fderiv ℝ (fun y : Space => F (t,y)) x e)) := by
      simpa only [zero_smul,zero_add,Function.comp_def] using hF.tendsto_slope_zero
    have hSeq : Tendsto differenceStep atTop (𝓝[≠] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => (differenceStep_pos n).ne'⟩
    exact hLim.comp hSeq

set_option maxHeartbeats 10000000 in
/-- The true density multiplier has continuous bounded spatial derivatives
through order `n` from the original background through order `n+2`. -/
theorem soundDensity_continuousBoundedSpatialDerivatives
    (n : ℕ) {T cMin : ℝ} (hMin : 0 < cMin)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x))) :
    HasContinuousBoundedSpatialDerivativesTo n (fun (t : Icc (0:ℝ) T) x =>
      densityOperator (fun y => (c (t,y))⁻¹) x) := by
  let I := Icc (0:ℝ) T
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)
  let w (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hw (t : I) : ContDiff ℝ ∞ (w t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hW : HasContinuousBoundedSpatialDerivativesTo n w :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) G w hw hG hG₀
  have hC := hW.map (WithLp.fstL 2 ℝ ℝ Space) hw
  change HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => c (t,x)-1) at hC
  have hC' : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => c (t,x)) := by
    simpa only [sub_add_cancel] using hC.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
  have hInv := hC'.inv hMin hc hLower
  exact hInv.map L (fun t => (hc t).inv (fun x => (hMin.trans_le (hLower t x)).ne'))

set_option maxHeartbeats 18000000 in
/-- Construct the density hypotheses of the spatial pressure projection
from the actual positive sound speed and its background Sobolev trace. -/
theorem soundDensity_spatial_coefficients_of_finite_background
    (n : ℕ) {T cMin cMax : ℝ} (_hT : 0 ≤ T) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (mc : Measurable c) (hc : ∀ t, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ t x, cMin ≤ c (t,x)) (hUpper : ∀ t x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x))) :
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    (∀ t, MemLp (ρ t) ∞ (volume : Measure Space)) ∧ (∀ t, 0 < ρ t 0) ∧
    (∀ t x, cMax⁻¹ ≤ ρ t x) ∧
    (∀ l : List Space, l.length ≤ n+1 → MemLp (D l) ∞ (labelSlabMeasure T)) ∧ (∀ l, StronglyMeasurable (D l)) ∧
    ∀ l : List Space, l.length ≤ n → ∃ M : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith M (fun x : Space => D l (t,x)) := by
  intro ρ D
  let I := Icc (0:ℝ) T
  have hPos (t : ℝ) (x : Space) : 0 < c (t,x) := hMin.trans_le (hLower t x)
  have hρDiff (t : ℝ) : ContDiff ℝ ∞ (ρ t) := (hc t).inv (fun x => (hPos t x).ne')
  have hρMem (t : ℝ) : MemLp (ρ t) ∞ (volume : Measure Space) := by
    apply memLp_top_of_bound (hρDiff t).continuous.aestronglyMeasurable cMin⁻¹
    refine Eventually.of_forall fun x => ?_
    change ‖(c (t,x))⁻¹‖ ≤ cMin⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hPos t x).le)]
    exact (inv_le_inv₀ (hPos t x) hMin).mpr (hLower t x)
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)
  let A (z : SpaceTime) := densityOperator (ρ z.1) z.2
  have hAMeas : Measurable A := L.continuous.measurable.comp mc.inv
  have hADiff (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => A (t,x)) := L.contDiff.comp (hρDiff t)
  have hDMeas (l : List Space) : StronglyMeasurable (D l) :=
    (measurable_spatialOrderedDerivative hAMeas hADiff l).stronglyMeasurable
  let B (t : I) (x : Space) := A (t,x)
  have hJets : HasContinuousBoundedSpatialDerivativesTo (n+1) B :=
    soundDensity_continuousBoundedSpatialDerivatives (n+1) hMin (fun t => hc t)
      (fun t => hLower t) hv G hG hG₀
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ I :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  refine ⟨hρMem,fun t => inv_pos.mpr (hPos t 0),fun t x =>
    (inv_le_inv₀ hMax (hPos t x)).mpr (hUpper t x),?_,hDMeas,?_⟩
  · intro l hl
    obtain ⟨g,hg,hgRep⟩ := hJets l hl
    obtain ⟨M,hBound⟩ := (isCompact_range hg.norm).bddAbove
    apply memLp_top_of_bound (hDMeas l).aestronglyMeasurable M
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hTime] with z hz
    let t : I := ⟨z.1,hz⟩
    have he : D l z = g t z.2 := (hgRep t z.2).symm
    rw [he]
    exact ((g t).norm_coe_le_norm z.2).trans (hBound (mem_range_self t))
  · intro l hl
    let F (t : I) (x : Space) := D l (t,x)
    have hF (t : I) : ContDiff ℝ ∞ (F t) := contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ l (hADiff t).contDiffOn)
    have hFJets : HasContinuousBoundedSpatialDerivativesTo 1 F := by
      intro k hk
      obtain ⟨g,hg,hgRep⟩ := hJets (k++l) (by simp only [List.length_append]; omega)
      refine ⟨g,hg,fun t x => ?_⟩
      exact (hgRep t x).trans (congrFun (orderedDerivative_append_eq k l (B t)) x)
    obtain ⟨g,hg,hgRep⟩ := (hFJets.fderiv hF) [] (by simp)
    obtain ⟨M,hBound⟩ := (isCompact_range hg.norm).bddAbove
    refine ⟨⟨max M 0,le_max_right _ _⟩,?_⟩
    filter_upwards [hTime] with t ht
    let s : I := ⟨t,ht⟩
    apply lipschitzWith_of_nnnorm_fderiv_le ((hF s).differentiable (by simp))
    intro x
    have hRep : g s x = fderiv ℝ (F s) x := hgRep s x
    change ‖fderiv ℝ (F s) x‖ ≤ max M 0
    rw [← hRep]
    exact ((g s).norm_coe_le_norm x).trans
      ((hBound (mem_range_self s)).trans (le_max_left _ _))

set_option maxHeartbeats 10000000 in
/-- Extending the density coefficient through the nearest time endpoint
gives the same pressure coefficient on the whole closed slab. -/
theorem soundDensity_finite_spatial_coefficients_on_closedSlab
    (n : ℕ) {T cMin cMax : ℝ} (hT : 0 ≤ T) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x))) :
    let ρ (t : ℝ) (x : Space) := (c (projIcc 0 T hT t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    (∀ t ∈ Icc 0 T, ∀ x, ρ t x = (c (t,x))⁻¹) ∧
    (∀ l t, t ∈ Icc 0 T → ∀ x, D l (t,x) =
      orderedDerivative l (densityOperator (fun y => (c (t,y))⁻¹)) x) ∧
    (∀ t, MemLp (ρ t) ∞ (volume : Measure Space)) ∧ (∀ t, 0 < ρ t 0) ∧
    (∀ t x, cMax⁻¹ ≤ ρ t x) ∧
    (∀ l : List Space, l.length ≤ n+1 → MemLp (D l) ∞ (labelSlabMeasure T)) ∧ (∀ l, StronglyMeasurable (D l)) ∧
    ∀ l : List Space, l.length ≤ n → ∃ M : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith M (fun x : Space => D l (t,x)) := by
  intro ρ D
  let C (z : SpaceTime) := c (projIcc 0 T hT z.1,z.2)
  have hC : Continuous C := by
    have hProjection : Continuous (fun z : SpaceTime => ((projIcc 0 T hT z.1 : ℝ),z.2)) :=
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd
    exact continuousOn_univ.mp (hContinuous.comp hProjection.continuousOn
      (fun z _ => ⟨(projIcc 0 T hT z.1).property,mem_univ z.2⟩))
  have hSlice (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => C (t,x)) := hc (projIcc 0 T hT t)
  have hG₀' (t : Icc (0:ℝ) T) : (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (C (t,x)-1,v (t,x)) := by
    simpa only [C,projIcc_of_mem hT t.property] using hG₀ t
  have hAgree (t : ℝ) (ht : t ∈ Icc 0 T) : ρ t = fun x => (c (t,x))⁻¹ := by
    funext x
    change (c (projIcc 0 T hT t,x))⁻¹ = (c (t,x))⁻¹
    rw [projIcc_of_mem hT ht]
  refine ⟨fun t ht x => congrFun (hAgree t ht) x,?_,
    soundDensity_spatial_coefficients_of_finite_background n hT hMin hMax hC.measurable hSlice
    (fun t => hLower (projIcc 0 T hT t)) (fun t => hUpper (projIcc 0 T hT t)) hv G hG hG₀'⟩
  intro l t ht x
  change orderedDerivative l (densityOperator (ρ t)) x = _
  rw [hAgree t ht]


end ChaplyginBlowup.Acoustic
