import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.SlabLipschitzCoefficientDifference
import ChaplyginBlowup.UnweightedMassVariational

/-! The pressure projection uses the true inverse sound speed. Its
spatial coefficients have measurable derivatives and uniformly
Lipschitz spatial slices on the slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev HasContinuousBoundedSpatialDerivativesTo

/-- A measurable scalar bounded on the slab is a bounded joint
coefficient for the spatial mass projection. -/
theorem densityOperator_memLp_on_slab {T C : ℝ} {c : SpaceTime → ℝ} (mc : Measurable c)
    (hc : ∀ t ∈ Icc 0 T, ∀ x : Space, |c (t,x)| ≤ C) :
    MemLp (fun z : SpaceTime => densityOperator (fun x => c (z.1,x)) z.2)
      ∞ (labelSlabMeasure T) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)
  have hm : Measurable (fun z : SpaceTime => densityOperator (fun x => c (z.1,x)) z.2) :=
    L.continuous.measurable.comp mc
  apply memLp_top_of_bound hm.aestronglyMeasurable (‖L‖*C)
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      fun _ h => Ioc_subset_Icc_self h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz
  change ‖L (c z)‖ ≤ ‖L‖*C
  exact (L.le_opNorm (c z)).trans
    (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hc z.1 hz z.2) (norm_nonneg L))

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

set_option maxHeartbeats 18000000 in
/-- Construct the density hypotheses of the spatial pressure projection
from the actual positive sound speed and its background Sobolev trace. -/
theorem soundDensity_spatial_coefficients_of_background
    {T cMin cMax : ℝ} (hT : 0 ≤ T) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (mc : Measurable c) (hc : ∀ t, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ t x, cMin ≤ c (t,x)) (hUpper : ∀ t x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x))) :
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    (∀ t, MemLp (ρ t) ∞ (volume : Measure Space)) ∧ (∀ t, 0 < ρ t 0) ∧
    (∀ t x, cMax⁻¹ ≤ ρ t x) ∧
    (∀ l, MemLp (D l) ∞ (labelSlabMeasure T)) ∧ (∀ l, StronglyMeasurable (D l)) ∧
    ∀ l, ∃ M : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith M (fun x : Space => D l (t,x)) := by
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
  let w (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hw (t : I) : ContDiff ℝ ∞ (w t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hJets (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n B := by
    have hW : HasContinuousBoundedSpatialDerivativesTo n w :=
      hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G w hw (hG (n+2)) hG₀
    have hC := hW.map (WithLp.fstL 2 ℝ ℝ Space) hw
    change HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => c (t,x) - 1) at hC
    have hC' : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => c (t,x)) := by
      simpa only [sub_add_cancel] using hC.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
        (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
    have hInv := hC'.inv hMin (fun t => hc t) (fun t x => hLower t x)
    exact hInv.map L (fun t => hρDiff t)
  obtain ⟨b,hb,_⟩ := exists_uniformSpatialDerivativeCaps_of_continuousBoundedSpatialDerivatives hT hJets
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ I :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  refine ⟨hρMem,fun t => inv_pos.mpr (hPos t 0),fun t x =>
    (inv_le_inv₀ hMax (hPos t x)).mpr (hUpper t x),?_,hDMeas,?_⟩
  · intro l
    apply memLp_top_of_bound (hDMeas l).aestronglyMeasurable (b l)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hTime] with z hz
    exact hb ⟨z.1,hz⟩ l z.2
  · intro l
    let F (t : I) (x : Space) := D l (t,x)
    have hF (t : I) : ContDiff ℝ ∞ (F t) := contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ l (hADiff t).contDiffOn)
    have hFJets : HasContinuousBoundedSpatialDerivativesTo 1 F := by
      intro k hk
      obtain ⟨g,hg,hgRep⟩ := hJets (k++l).length (k++l) le_rfl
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
theorem soundDensity_spatial_coefficients_on_closedSlab
    {T cMin cMax : ℝ} (hT : 0 ≤ T) (hMin : 0 < cMin) (hMax : 0 < cMax)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x))) :
    let ρ (t : ℝ) (x : Space) := (c (projIcc 0 T hT t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    (∀ t ∈ Icc 0 T, ∀ x, ρ t x = (c (t,x))⁻¹) ∧
    (∀ l t, t ∈ Icc 0 T → ∀ x, D l (t,x) =
      orderedDerivative l (densityOperator (fun y => (c (t,y))⁻¹)) x) ∧
    (∀ t, MemLp (ρ t) ∞ (volume : Measure Space)) ∧ (∀ t, 0 < ρ t 0) ∧
    (∀ t x, cMax⁻¹ ≤ ρ t x) ∧
    (∀ l, MemLp (D l) ∞ (labelSlabMeasure T)) ∧ (∀ l, StronglyMeasurable (D l)) ∧
    ∀ l, ∃ M : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith M (fun x : Space => D l (t,x)) := by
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
    soundDensity_spatial_coefficients_of_background hT hMin hMax hC.measurable hSlice
    (fun t => hLower (projIcc 0 T hT t)) (fun t => hUpper (projIcc 0 T hT t)) hv G hG hG₀'⟩
  intro l t ht x
  change orderedDerivative l (densityOperator (ρ t)) x = _
  rw [hAgree t ht]

set_option maxHeartbeats 14000000 in
/-- The normalized density path in the pressure solver is continuous in
the spatial essential-supremum norm on the closed time interval. -/
theorem soundDensity_projection_continuousOn_of_background
    {T cMin : ℝ} (hMin : 0 < cMin) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo 2 (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x))) :
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    ∀ (hρ : ∀ t, AEMeasurable (ρ t) volume)
      (hSmall : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2),
    ContinuousOn (fun t => densityCoefficient (ρ t) (hρ t) (hSmall t)) (Icc 0 T) := by
  intro ρ hρ hSmall
  let I := Icc (0:ℝ) T
  let w (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hw (t : I) : ContDiff ℝ ∞ (w t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hW : HasContinuousBoundedSpatialDerivativesTo 0 w :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G w hw hG hG₀
  have hC := hW.map (WithLp.fstL 2 ℝ ℝ Space) hw
  change HasContinuousBoundedSpatialDerivativesTo 0 (fun (t : I) x => c (t,x) - 1) at hC
  have hC' : HasContinuousBoundedSpatialDerivativesTo 0 (fun (t : I) x => c (t,x)) := by
    simpa only [sub_add_cancel] using hC.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
  obtain ⟨C,hCpath,hCRep⟩ := hC' [] (by simp)
  obtain ⟨P,hPpath,hPRep⟩ := (hC'.inv hMin hc hLower) [] (by simp)
  let B (t : I) := (C t 0) • P t - BoundedContinuousFunction.const Space (1:ℝ)
  have hB : Continuous B := by
    have hOrigin : Continuous (fun t : I => C t 0) :=
      (BoundedContinuousFunction.evalCLM ℝ (0:Space)).continuous.comp hCpath
    exact (hOrigin.smul hPpath).sub continuous_const
  have hRep (t : I) (x : Space) : B t x = relativeDensity (ρ t) x := by
    change C t 0 * P t x-1 = (c (t,x))⁻¹ / (c (t,0))⁻¹ - 1
    have h₀ : C t 0 = c (t,0) := hCRep t 0
    have h₁ : P t x = (c (t,x))⁻¹ := hPRep t x
    rw [h₀,h₁,div_inv_eq_mul,mul_comm]
  let a (t : I) := densityCoefficient (ρ t) (hρ t) (hSmall t)
  have hDist (t s : I) : dist (a t) (a s) ≤ dist (B t) (B s) := by
    change dist (a t).val (a s).val ≤ dist (B t) (B s)
    rw [dist_eq_norm (a t).val (a s).val]
    have hDiff : ∀ᵐ x ∂(volume : Measure Space), ‖((a t).val-(a s).val) x‖ ≤ dist (B t) (B s) := by
      filter_upwards [Lp.coeFn_sub (a t).val (a s).val,
        densityCoefficient_ae (ρ t) (hρ t) (hSmall t),
        densityCoefficient_ae (ρ s) (hρ s) (hSmall s)] with x hx ht hs
      rw [hx,Pi.sub_apply,ht,hs,← hRep t x,← hRep s x]
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := B t) (g := B s) x
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hDiff)
    simpa only [Lp.norm_def,eLpNorm_exponent_top,ENNReal.toReal_ofReal dist_nonneg] using h
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hAt : ContinuousAt B s := hB.continuousAt
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hAt ε hε
  exact ⟨δ,hδ,fun t ht => (hDist t s).trans_lt (hNear ht)⟩

end ChaplyginBlowup.Acoustic
