import ChaplyginBlowup.AcousticBesselPotentialTime
import ChaplyginBlowup.WeakBalanceCoefficient
import ChaplyginBlowup.TimeGraphMapTrace
import ChaplyginBlowup.SpatialCoefficientTimeContinuity

/-! The Bessel gradient of the actual acoustic density ratio lies in the
physical time graph. Its time derivative comes from the original mass
equation and the two derivatives of the sound speed in the product rule. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

set_option maxHeartbeats 6600000 in
theorem AcousticDriveSolution.besselSoundRatio_timeGraph
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ}
    {v J : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space))) (i : Fin 3) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let p := Y.state.p
    let V (z : SpaceTime) := vectorFlux (c z) (v z) (Y.state.q z) (p z)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let R (z : SpaceTime) := c z*(Y.source.p z+2*γ z*p z)+timePartial c z*p z-
      ⟪spatialGradient c z,V z⟫
    MemLp c ∞ μ → MemLp (fun z => (c z)⁻¹) ∞ μ → MemLp v ∞ μ →
    MemLp γ ∞ μ → MemLp (timePartial c) ∞ μ → MemLp (spatialGradient c) ∞ μ →
    ∃ (U B : TimeL2 T ScalarL2) (A : TimeL2 T (HilbertSpatialL2 Space)),
      (∀ᵐ t ∂τ, (fun x => c (t,x)*p (t,x)) =ᵐ[volume] U t) ∧
      (∀ᵐ t ∂τ, (fun x => c (t,x) • V (t,x)) =ᵐ[volume] A t) ∧
      (∀ᵐ t ∂τ, (fun x => R (t,x)) =ᵐ[volume] B t) ∧
      let S := (besselGradientL2 i).comp complexifySpatialL2
      let H (j : Fin 3) := ((besselHessianL2 i j).comp complexifySpatialL2).comp (spatialComponent j)
      WithLp.toLp 2 (S.compLpL 2 τ U,S.compLpL 2 τ B+∑ j : Fin 3, (H j).compLpL 2 τ A) ∈
        H1 (E := Sobolev.SpatialL2) T := by
  intro τ μ p V γ R hc₂ hcInv hv hγ ht hx
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hP : MemLp p 2 μ := P.lipschitz.comp_memLp P.map_zero Y.state_l2
  have hQ : MemLp Y.state.q 2 μ := Q.lipschitz.comp_memLp Q.map_zero Y.state_l2
  have hSource : MemLp Y.source.p 2 μ := P.lipschitz.comp_memLp P.map_zero Y.source_l2
  have hCP : MemLp (fun z => c z*p z) 2 μ := hP.mul' hc₂
  have hV : MemLp V 2 μ :=
    (hQ.smul hcInv).sub (hv.smul hP)
  have hA : MemLp (fun z => c z • V z) 2 μ := hV.smul hc₂
  have hF : MemLp (fun z => Y.source.p z+2*γ z*p z) 2 μ := hSource.add (hP.mul' (hγ.const_mul 2))
  have hI : MemLp (fun z => ⟪spatialGradient c z,V z⟫) 2 μ := by
    have h := (hV.norm.mul' hx.norm : MemLp (fun z => ‖spatialGradient c z‖*‖V z‖) 2 μ)
    refine h.mono (hx.1.inner hV.1) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_inner_le_norm (𝕜 := ℝ) _ _
  have hB : MemLp R 2 μ := ((hF.mul' hc₂).add (hP.mul' ht)).sub hI
  let U := productL2Slices (μ := τ) (ν := (volume : Measure Space)) (hCP.toLp _)
  let A := productL2Slices (μ := τ) (ν := (volume : Measure Space)) (hA.toLp _)
  let B := productL2Slices (μ := τ) (ν := (volume : Measure Space)) (hB.toLp _)
  have hUrep : ∀ᵐ t ∂τ, (fun x => c (t,x)*p (t,x)) =ᵐ[volume] U t := memLp_timeSlice_rep hCP
  have hArep : ∀ᵐ t ∂τ, (fun x => c (t,x) • V (t,x)) =ᵐ[volume] A t := memLp_timeSlice_rep hA
  have hBrep : ∀ᵐ t ∂τ, (fun x => R (t,x)) =ᵐ[volume] B t := memLp_timeSlice_rep hB
  exact ⟨U,B,A,hUrep,hArep,hBrep,
    (Y.soundRatio_weakBalance hc).besselGradient_mem_timeGraph hT U B A hUrep hArep hBrep i⟩

set_option maxHeartbeats 6800000 in
theorem AcousticDriveSolution.besselSoundRatio_initial_trace
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ} {v G : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f G) (i : Fin 3)
    {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ∀ x, |c (t,x)| ≤ C)
    (hc : ∀ t ∈ Icc 0 T, Continuous (fun x : Space => c (t,x)))
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x : Space, |c (t,x)-c (s,x)| ≤ L*dist t s)
    (U : TimeL2 T ScalarL2)
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] U t)
    (J : H1 (E := Sobolev.SpatialL2) T)
    (hJ : (J : Graph T Sobolev.SpatialL2).fst =
      ((besselGradientL2 i).comp complexifySpatialL2).compLpL 2 (timeMeasure T) U) :
    trace hT J (leftEndpoint hT.le) = 0 := by
  let A (t : ℝ) (x : Space) :=
    c (projIcc 0 T hT.le t,x) • ContinuousLinearMap.id ℝ ℝ
  have hAon (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      A t x = c (t,x) • ContinuousLinearMap.id ℝ ℝ := by
    simp only [A,projIcc_of_mem hT.le ht]
  have hA (t : ℝ) : MemLp (A t) ∞ (volume : Measure Space) := by
    let s := projIcc 0 T hT.le t
    apply memLp_top_of_bound ((hc s s.property).smul continuous_const).aestronglyMeasurable C
    filter_upwards with x
    change ‖c (s,x) • ContinuousLinearMap.id ℝ ℝ‖ ≤ C
    rw [norm_smul,norm_id,mul_one,Real.norm_eq_abs]
    exact hC s s.property x
  let M (t : ℝ) := spatialCoefficientL2 (hA t)
  have hM : LipschitzOnWith L M (Icc 0 T) := by
    apply spatialCoefficientL2_lipschitzOn hA
    intro t ht s hs
    filter_upwards with x
    change ‖A t x-A s x‖ ≤ _
    rw [hAon t ht x,hAon s hs x]
    have he : c (t,x) • ContinuousLinearMap.id ℝ ℝ-c (s,x) • ContinuousLinearMap.id ℝ ℝ =
        (c (t,x)-c (s,x)) • ContinuousLinearMap.id ℝ ℝ :=
      (sub_smul (c (t,x)) (c (s,x)) (ContinuousLinearMap.id ℝ ℝ)).symm
    rw [he,norm_smul,norm_id,mul_one,Real.norm_eq_abs]
    exact hL t ht s hs x
  have hm : Continuous (fun t : Icc (0:ℝ) T => M t) :=
    continuousOn_iff_continuous_domRestrict.mp hM.continuousOn
  let V : Trace T ScalarL2 := ⟨fun t => M t (acousticScalarL2 (Y.energyTrace t)),
    hm.clm_apply (acousticScalarL2.continuous.comp Y.energyTrace.continuous)⟩
  have hTmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))).mono
      (fun _ h => Ioc_subset_Icc_self h)
  have hV : U = traceToLp hT.le V := by
    apply Lp.ext
    filter_upwards [hU,traceToLp_ae hT.le V,hTmem] with t hUt hVt ht
    let s : Icc (0:ℝ) T := ⟨t,ht⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le ht
    change U t = traceToLp hT.le V t
    rw [hVt,traceExtension,hs]
    change U t = M t (acousticScalarL2 (Y.energyTrace s))
    apply Lp.ext
    filter_upwards [hUt,spatialCoefficientL2_ae (hA t) (acousticScalarL2 (Y.energyTrace s)),
      acousticScalarL2_ae (Y.energyTrace s),Y.trace_rep s] with x hx hMx hp hE
    rw [show M t (acousticScalarL2 (Y.energyTrace s)) x = _ from hMx,hp,hAon t ht x]
    change U t x = c (t,x)*(Y.energyTrace s x).fst
    have hp' : (Y.energyTrace s x).fst = Y.state.p (t,x) :=
      congrArg (fun z : AcousticFibre => z.fst) hE.symm
    rw [hp']
    exact hx.symm
  let S := (besselGradientL2 i).comp complexifySpatialL2
  have hTrace := trace_eq_map_of_graphValue hT S V J (hJ.trans (congrArg
    (S.compLpL 2 (timeMeasure T)) hV))
  rw [hTrace]
  change S (M 0 (acousticScalarL2 (Y.energyTrace (leftEndpoint hT.le)))) = 0
  rw [Y.zero_trace,map_zero,map_zero,map_zero]

end ChaplyginBlowup.Acoustic
