import ChaplyginBlowup.SlowRayNormalizedHistoryTraces
import ChaplyginBlowup.LeadingHistoryActualClosedTrace
import ChaplyginBlowup.LeadingHistoryPhysicalTraceCoercivity

/-! The actual uncut second-packet history has smooth label dependence
in the time-trace norm. Coercivity comes from its own slow enthalpy. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Variational

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

theorem historyForm_eq_of_closed_agreement {L : ℝ} (hL : 0 < L)
    {H K : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 L)) (hK : ContinuousOn K (Icc 0 L))
    (same : EqOn H K (Icc 0 L)) (w : H1 (E := Space) L) :
    historyForm hL hH w w = historyForm hL hK w w := by
  have potential : historyPotential hL hH w = historyPotential hL hK w := by
    apply Lp.ext
    filter_upwards [historyPotential_ae hL hH w,historyPotential_ae hL hK w,
      MeasureTheory.ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t h k ht
    rw [h,k,same (Ioc_subset_Icc_self ht)]
  exact congrArg (fun y : TimeL2 L Space => ⟪(w : Graph L Space).snd,(w : Graph L Space).snd⟫_ℝ-
    ⟪y,(w : Graph L Space).fst⟫_ℝ) potential

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
theorem exists_slow_ray_smooth_history_trace
    {μ L T P seedTime absolute budget : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (hL : 0 < L) (last : L ≤ μ*T) (hP : 0 < P)
    (rates : SlowParticleRayMatrices μ L f Φ)
    (action : SlowParticleHistoryAction μ L seedTime absolute budget f Φ)
    (coeff : SlowRayLabelCoefficientBounds μ T P f Φ)
    {m₀ : Space} (hn : m₀ ≠ 0) (ξ : P₂) (u : Space → ℝ → Space) :
    let X := slowParticleMap μ Φ
    let v (w : SpaceTime) : Space := μ⁻¹ • f.v (w.1/μ) w.2
    let I := Icc (0:ℝ) L
    let Q₀ := fixedTransverseFrame m₀ hn
    let F (a : Space) (τ : ℝ) := velocityJacobian X (τ,a)
    let M (a : Space) (τ : ℝ) := velocityJacobian v (flowLift X (τ,a))
    let H (a : Space) (τ : ℝ) := slowPressureSpatialHessian μ f (τ,Φ (τ/μ) a)
    let m (a : Space) (τ : ℝ) := transportedPhaseCovector X m₀ (τ,a)
    ContDiffOn ℝ ∞ X (I ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)) →
    (∀ a, ∃ hH : ContinuousOn (H a) I, IsTransverseH1History hL hH (M a) (m a) (F a L (Q₀ ξ)) (u a)) →
    ∃ (Q Q₁ : Space → Trace L (P₂ →L[ℝ] Space)) (W : Space → Trace L P₂),
      ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q₁ ∧ ContDiff ℝ ∞ W ∧
      (∀ a, totalTimeIntegral hL.le (traceToLp hL.le (W a)) = ξ) ∧
      ∀ a (t : I),
        Q a t = (F a t).comp Q₀.toContinuousLinearMap ∧
        Q₁ a t = (M a t).comp (Q a t) ∧
        HasDerivWithinAt (traceExtension hL.le (Q a)) (Q₁ a t) I (t:ℝ) ∧
        (∀ y, ‖y‖ ≤ P*‖Q a t y‖) ∧
        Q a t (W a t) = u a t ∧
        HasDerivWithinAt (traceExtension hL.le (W a))
          (-(2:ℝ) • ((Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint) (Q₁ a t (W a t))) I (t:ℝ) := by
  intro X v I Q₀ F M H m smoothX smoothV hist
  obtain ⟨Q,Q₁,V,W,hQ,hQ₁,_hV,mean,read⟩ :=
    exists_slow_ray_normalized_history_traces hL last hP rates coeff hn ξ u smoothX smoothV hist
  obtain ⟨_,_,_,_,form⟩ := action
  choose hc _hSign hForm using form
  let Htrace (a : Space) : Trace L (Space →L[ℝ] Space) := ⟨fun t => H a t,(hc a).domRestrict⟩
  have htRead (a : Space) : EqOn (traceExtension hL.le (Htrace a)) (H a) I := by
    intro t ht
    rw [traceExtension,projIcc_of_mem hL.le ht]
    rfl
  have qRead (a : Space) : EqOn (traceExtension hL.le (Q a))
      (fun t => (F a t).comp Q₀.toContinuousLinearMap) I := by
    intro t ht
    rw [traceExtension,projIcc_of_mem hL.le ht]
    exact (read a ⟨t,ht⟩).1
  have q₁Read (a : Space) : EqOn (traceExtension hL.le (Q₁ a))
      (fun t => ((M a t).comp (F a t)).comp Q₀.toContinuousLinearMap) I := by
    intro t ht
    rw [traceExtension,projIcc_of_mem hL.le ht]
    have h := read a ⟨t,ht⟩
    rw [h.2.1,h.1]
    change (M a t).comp ((F a t).comp Q₀.toContinuousLinearMap) =
      ((M a t).comp (F a t)).comp Q₀.toContinuousLinearMap
    rw [comp_assoc]
  have dQ (a : Space) (t : ℝ) (ht : t ∈ Ioo 0 L) :
      HasDerivAt (traceExtension hL.le (Q a)) (traceExtension hL.le (Q₁ a) t) t := by
    have atT : t ∈ I := Ioo_subset_Icc_self ht
    rw [traceExtension,projIcc_of_mem hL.le atT]
    exact ((read a ⟨t,atT⟩).2.2.2.1).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have dQ₁ (a : Space) (t : ℝ) (ht : t ∈ Ioo 0 L) :
      HasDerivAt (traceExtension hL.le (Q₁ a))
        (-((traceExtension hL.le (Htrace a) t).comp (traceExtension hL.le (Q a) t))) t := by
    have atT : t ∈ I := Ioo_subset_Icc_self ht
    have near : I ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have exactRate := ((rates.2.2 a t atT).2.2.2.1).hasDerivAt near
    have d := exactRate.clm_comp (hasDerivAt_const t Q₀.toContinuousLinearMap)
    simp only [comp_zero,add_zero,neg_comp,comp_assoc] at d
    rw [htRead a atT,qRead a atT]
    exact d.congr_of_eventuallyEq (by
      filter_upwards [near] with τ hτ
      exact q₁Read a hτ)
  have sub : I ⊆ Icc 0 (μ*T) := Icc_subset_Icc_right last
  have hVcap (a : Space) (t : I) : ‖V a t‖ ≤ P := by
    rw [(read a t).2.2.1]
    exact ((coeff t (sub t.property)).1 a).2.2.1
  have hPhysical (a : Space) (w : H1 (E := Space) L) (zero : trace hL w (leftEndpoint hL.le) = 0) :
      (1/2:ℝ)*‖(w : Graph L Space).snd‖^2 ≤
        historyForm hL ((Htrace a).continuous.comp (continuous_projIcc (h := hL.le))).continuousOn w w := by
    have eq := historyForm_eq_of_closed_agreement hL
      ((Htrace a).continuous.comp (continuous_projIcc (h := hL.le))).continuousOn (hc a) (htRead a) w
    rw [eq]
    exact (hForm a w zero).1
  obtain ⟨Wmul,_,hWmul⟩ := exists_timeTraceMultiplier (E := P₂) (F := Space) hL.le
  let κ := ((1/2:ℝ)/(P^2*(1+L*P)^2))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hCo (a : Space) := leadingHistory_traceCoercivity_of_physicalAction hL hP hP.le Wmul hWmul
    (Q a) (Q₁ a) (V a) (Htrace a)
    (fun t => (read a t).2.1.trans (by rw [(read a t).2.2.1])) (dQ a) (dQ₁ a) (hVcap a)
    (fun t => (read a t).2.2.2.2.1) (hPhysical a)
  have smoothW : ContDiff ℝ ∞ W := contDiffOn_univ.mp
    (leadingHistory_contDiffOn_actualClosedTrace hL hκ hP isOpen_univ Wmul hWmul Q Q₁ W ξ
      hQ.contDiffOn hQ₁.contDiffOn (fun a _ t => (read a t).2.2.2.1)
      (fun a _ t => (read a t).2.2.2.2.1) (fun a _ => mean a)
      (fun a _ t => (read a t).2.2.2.2.2.2) (fun a _ => hCo a))
  refine ⟨Q,Q₁,W,hQ,hQ₁,smoothW,mean,?_⟩
  intro a t
  have h := read a t
  exact ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩

end ChaplyginBlowup.Seed
