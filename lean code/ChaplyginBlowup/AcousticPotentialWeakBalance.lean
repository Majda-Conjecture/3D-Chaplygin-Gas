import ChaplyginBlowup.AcousticLocalizedPotentialTrace
import ChaplyginBlowup.AcousticTimeTestGraph
import ChaplyginBlowup.SymmetricPhysicalTesting
import ChaplyginBlowup.AcousticWeakLocalization
import ChaplyginBlowup.TimeInnerParts

/-! The true time primitive of the potential gives the original
spacetime weak equation on every compact smooth test. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private abbrev ScalarSlab (T : ℝ) := TimeL2 T ScalarL2

set_option maxHeartbeats 4100000 in
private theorem timePairing_physical {T : ℝ} (u v : ScalarSlab T) {U V : SpaceTime → ℝ}
    (hUm : AEStronglyMeasurable U ((timeMeasure T).prod (volume : Measure Space)))
    (hVm : AEStronglyMeasurable V ((timeMeasure T).prod (volume : Measure Space)))
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => U (t,x)) =ᵐ[volume] u t)
    (hV : ∀ᵐ t ∂timeMeasure T, (fun x => V (t,x)) =ᵐ[volume] v t) :
    Integrable (fun z => ⟪U z,V z⟫) ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∫ z, ⟪U z,V z⟫ ∂(timeMeasure T).prod volume) = ⟪u,v⟫ := by
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let e := productL2Slices (E := ℝ) (μ := timeMeasure T) (ν := (volume : Measure Space))
  let u' := e.symm u
  let v' := e.symm v
  have hU' : U =ᵐ[μ] u' := by
    apply ae_eq_of_timeSlices hUm (Lp.aestronglyMeasurable u')
    filter_upwards [hU,joint_representative_ae u] with t ht htu
    exact ht.trans htu
  have hV' : V =ᵐ[μ] v' := by
    apply ae_eq_of_timeSlices hVm (Lp.aestronglyMeasurable v')
    filter_upwards [hV,joint_representative_ae v] with t ht htv
    exact ht.trans htv
  have h : (fun z => ⟪U z,V z⟫) =ᵐ[μ] fun z => ⟪u' z,v' z⟫ := by
    filter_upwards [hU',hV'] with z hu hv
    rw [hu,hv]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) u' v').congr h.symm,?_⟩
  rw [integral_congr_ae h,← L2.inner_def]
  exact e.symm.inner_map_map u v

set_option maxHeartbeats 10500000 in
private theorem exists_potential_testGraph {T : ℝ} (hT : 0 < T) {φ : SpaceTime → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ Prod.fst ⁻¹' Ioo 0 T) :
    ∃ W : H1 (E := ScalarL2) T,
      trace hT W (leftEndpoint hT.le) = 0 ∧ trace hT W (rightEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => φ (t,x)) =ᵐ[volume] (W : Graph T ScalarL2).fst t) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => timePartial φ (t,x)) =ᵐ[volume] (W : Graph T ScalarL2).snd t) := by
  obtain ⟨u,du,d,huD,hdu,_,_,hRep⟩ := exists_physicalTestPath (E := ℝ) hφ hK
  have hc : ContinuousOn u (Icc 0 T) := fun t _ => (huD t).continuousAt.continuousWithinAt
  obtain ⟨W,hW,hWD,hWt⟩ := exists_timeTestGraph (E := ScalarL2) hT hc hdu.continuousOn
    (fun t _ => huD t)
  have hZero (t : ℝ) (ht : t ∉ Ioo 0 T) : u t = 0 := by
    apply Lp.ext
    filter_upwards [(hRep t).1,Lp.coeFn_zero ℝ 2 (volume : Measure Space)] with x hx h0
    rw [hx,h0,Pi.zero_apply]
    exact Function.notMem_support.mp (fun h => ht (hS (subset_tsupport _ h)))
  refine ⟨W,(hWt _).trans (hZero 0 (fun h => lt_irrefl _ h.1)),
    (hWt _).trans (hZero T (fun h => lt_irrefl _ h.2)),?_,?_⟩
  · rw [hW]
    filter_upwards [continuousTimeL2_ae hc] with t ht
    exact (hRep t).1.symm.trans (EventuallyEq.of_eq (congrArg (fun v : ScalarL2 => (v : Space → ℝ)) ht.symm))
  · rw [hWD]
    filter_upwards [continuousTimeL2_ae hdu.continuousOn] with t ht
    exact (hRep t).2.1.symm.trans (EventuallyEq.of_eq (congrArg (fun v : ScalarL2 => (v : Space → ℝ)) ht.symm))

set_option maxHeartbeats 15800000 in
theorem acoustic_potentialBalance_of_primitive {T : ℝ} (hT : 0 < T)
    (ψ : Trace T Potential) (A : ScalarSlab T) {B : ℝ → Potential} (hB : MemLp B 2 (timeMeasure T))
    (hψ : ∀ t : Icc (0:ℝ) T,
      ((ψ t-ψ (leftEndpoint hT.le) : Potential) : Space → ℝ) =ᵐ[volume]
        fun x => (∫ s in 0..(t : ℝ), A s) x + (∫ s in 0..(t : ℝ), B s) x)
    {P a b : SpaceTime → ℝ}
    (hPm : AEStronglyMeasurable P ((timeMeasure T).prod (volume : Measure Space)))
    (ham : AEStronglyMeasurable a ((timeMeasure T).prod (volume : Measure Space)))
    (hbm : AEStronglyMeasurable b ((timeMeasure T).prod (volume : Measure Space)))
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume] (traceExtension hT.le ψ t : Potential))
    (ha : ∀ᵐ t ∂timeMeasure T, (fun x => a (t,x)) =ᵐ[volume] A t)
    (hb : ∀ᵐ t ∂timeMeasure T, (fun x => b (t,x)) =ᵐ[volume] B t) :
    WeakBalanceOn (Ioo 0 T) P 0 (a+b) := by
  intro φ hφ hK hS
  let K := Prod.snd '' tsupport φ
  have hKc : IsCompact K := hK.isCompact.image continuous_snd
  let χ := K.indicator (fun _ => (1:ℝ))
  have hμ : (volume : Measure Space) K ≠ ⊤ := hKc.measure_lt_top.ne
  have hχ (p : ℝ≥0∞) : MemLp χ p (volume : Measure Space) :=
    memLp_indicator_const p hKc.measurableSet 1 (Or.inr hμ)
  obtain ⟨W,hW,hG⟩ := localized_potential_H1_of_primitive hT ψ A hB hψ (hχ 3) (hχ ⊤)
  obtain ⟨V,hV₀,hVT,hV,hVD⟩ := exists_potential_testGraph hT hφ hK hS
  have hTime := H1_inner_time_parts hT W V
  rw [hV₀,hVT,inner_zero_right,inner_zero_right,sub_self] at hTime
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let Y (z : SpaceTime) := χ z.2*P z
  let F (z : SpaceTime) := χ z.2*(a z+b z)
  have hcχ : AEStronglyMeasurable (fun z : SpaceTime => χ z.2) μ := (hχ 2).1.comp_snd
  have hY : ∀ᵐ t ∂timeMeasure T, (fun x => Y (t,x)) =ᵐ[volume] (W : Graph T ScalarL2).fst t := by
    filter_upwards [hW,hP] with t ht hp
    filter_upwards [ht,hp] with x hx hpx
    exact (congrArg (χ x * ·) hpx).trans hx.symm
  have hF : ∀ᵐ t ∂timeMeasure T, (fun x => F (t,x)) =ᵐ[volume] (W : Graph T ScalarL2).snd t := by
    filter_upwards [hG,ha,hb] with t ht ha' hb'
    filter_upwards [ht,ha',hb'] with x hx hax hbx
    change χ x*(a (t,x)+b (t,x)) = _
    rw [hax,hbx,hx]
  have hφm := hφ.continuous.aestronglyMeasurable (μ := μ)
  have hDm : AEStronglyMeasurable (timePartial φ) μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((1,0) : SpaceTime)))).aestronglyMeasurable
  obtain ⟨hI₁,hE₁⟩ := timePairing_physical (W : Graph T ScalarL2).snd (V : Graph T ScalarL2).fst
    (U := F) (V := φ) (hcχ.mul (ham.add hbm)) hφm hF hV
  obtain ⟨hI₂,hE₂⟩ := timePairing_physical (W : Graph T ScalarL2).fst (V : Graph T ScalarL2).snd
    (U := Y) (V := timePartial φ) (hcχ.mul hPm) hDm hY hVD
  let E := balanceTest P 0 (a+b) φ
  have hZero (z : SpaceTime) (hz : z ∉ tsupport φ) : φ z = 0 ∧ timePartial φ z = 0 :=
    ⟨Function.notMem_support.mp (fun h => hz (subset_tsupport _ h)),
      by simp [timePartial,fderiv_of_notMem_tsupport ℝ hz]⟩
  have hEq : E = fun z => ⟪F z,φ z⟫+⟪Y z,timePartial φ z⟫ := by
    funext z
    by_cases hz : z ∈ tsupport φ
    · have hx : z.2 ∈ K := ⟨z,hz,rfl⟩
      have hχ₁ : χ z.2 = 1 := indicator_of_mem hx _
      simp [E,F,Y,balanceTest,hχ₁,Pi.add_apply,add_comm,mul_comm]
    · obtain ⟨hh,hht⟩ := hZero z hz
      simp [E,balanceTest,hh,hht]
  change Integrable E volume ∧ (∫ z, E z) = 0
  refine integral_zero_of_supported_slab (T := T) (f := E) ?_
    ((hI₁.add hI₂).congr (EventuallyEq.of_eq hEq.symm)) ?_
  · intro z hz
    have h := hZero z (fun ht => hz ⟨(hS ht).1,(hS ht).2.le⟩)
    simp [E,balanceTest,h.1,h.2]
  · change (∫ z, E z ∂μ) = 0
    rw [hEq,integral_add hI₁ hI₂,hE₁,hE₂]
    exact hTime

end ChaplyginBlowup.Acoustic

