import ChaplyginBlowup.ClosedSlowRayHistoryAmplitudeBound
import ChaplyginBlowup.TransverseClosedFrameTraces
import ChaplyginBlowup.LeadingHistoryActualNormalizedTrace

/-! Read the fixed transverse coordinates and their prescribed mean
from the existing physical histories on the same slow particles. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Variational

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 16000000 in
theorem exists_slow_ray_normalized_history_traces
    {μ L T P : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (hL : 0 < L) (last : L ≤ μ*T) (hP : 0 < P)
    (rates : SlowParticleRayMatrices μ L f Φ)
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
    ∃ (Q Q₁ : Space → Trace L (P₂ →L[ℝ] Space))
      (V : Space → Trace L (Space →L[ℝ] Space)) (W : Space → Trace L P₂),
      ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q₁ ∧ ContDiff ℝ ∞ V ∧
      (∀ a, totalTimeIntegral hL.le (traceToLp hL.le (W a)) = ξ) ∧
      ∀ a (t : I),
        Q a t = (F a t).comp Q₀.toContinuousLinearMap ∧
        Q₁ a t = (M a t).comp (Q a t) ∧
        V a t = M a t ∧
        HasDerivWithinAt (traceExtension hL.le (Q a)) (Q₁ a t) I (t:ℝ) ∧
        (∀ y, ‖y‖ ≤ P*‖Q a t y‖) ∧
        Q a t (W a t) = u a t ∧
        HasDerivWithinAt (traceExtension hL.le (W a))
          (-(2:ℝ) • ((Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint) (Q₁ a t (W a t))) I (t:ℝ) := by
  intro X v I Q₀ F M H m smoothX smoothV hist
  have sub : I ⊆ Icc 0 (μ*T) := Icc_subset_Icc_right last
  obtain ⟨Q,Q₁,V,hQ,hQ₁,hV,_hQj,_hQ₁j,frame⟩ :=
    exists_transverseClosedFrameTraces_of_actualFlow hL rates.1 Q₀.toContinuousLinearMap hn
      (range_fixedTransverseFrame m₀ hn) smoothX smoothV
  have onto (y : Space) (hy : ⟪m₀,y⟫_ℝ = 0) : ∃ w, Q₀ w = y := by
    change y ∈ Set.range Q₀
    rwa [range_fixedTransverseFrame m₀ hn]
  have hUnit (a : Space) (t : ℝ) (ht : t ∈ I) : IsUnit (F a t) := (rates.2.2 a t ht).1
  have dF (a : Space) (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (F a) (M a t*F a t) I t := (rates.2.2 a t ht).2.2.1
  have fiber (a : Space) (t : I) (y : P₂) : ‖y‖ ≤ P*‖Q a t y‖ := by
    have invCap := ((coeff t (sub t.property)).1 a).2.1
    have h := congrArg (fun A : Space →L[ℝ] Space => A (Q₀ y))
      (Ring.inverse_mul_cancel (F a t) (hUnit a t t.property))
    change inverseFlowJacobian X (t,a) (F a t (Q₀ y)) = Q₀ y at h
    have read : inverseFlowJacobian X (t,a) (Q a t y) = Q₀ y := by
      rw [(frame a t).1]
      exact h
    calc
      _ = ‖inverseFlowJacobian X (t,a) (Q a t y)‖ := by rw [read,Q₀.norm_map]
      _ ≤ _ := (inverseFlowJacobian X (t,a)).le_of_opNorm_le invCap _
  have each (a : Space) : ∃ W : Trace L P₂,
      totalTimeIntegral hL.le (traceToLp hL.le W) = ξ ∧
      ∀ t : I, Q a t (W t) = u a t ∧
        HasDerivWithinAt (traceExtension hL.le W)
          (-(2:ℝ) • ((Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint) (Q₁ a t (W t))) I (t:ℝ) := by
    obtain ⟨_,η,w,left,right,dη,du,orth,_trace,_weak,_boundary,_min⟩ := hist a
    have huc : ContinuousOn (u a) I := fun t ht => (du t ht).continuousAt.continuousWithinAt
    obtain ⟨z,z₀,zL,_,_,_,hAmp⟩ := history_fixedCarrier_coordinates_of_closed_flow_rates
      (X := X) (v := v) hL (hUnit a) (dF a) Q₀ onto left ξ right dη huc orth
    let R (t : ℝ) := Q₀.toContinuousLinearMap.adjoint.comp (inverseFlowJacobian X (t,a))
    have hLeft (t : I) (y : P₂) : R t (Q a t y) = y := by
      rw [(frame a t).1]
      have h := congrArg (fun V : Space →L[ℝ] Space => V (Q₀ y))
        (Ring.inverse_mul_cancel (F a t) (hUnit a t t.property))
      change inverseFlowJacobian X (t,a) (F a t (Q₀ y)) = Q₀ y at h
      change Q₀.toContinuousLinearMap.adjoint (inverseFlowJacobian X (t,a) (F a t (Q₀ y))) = y
      rw [h]
      exact congrArg (fun V : P₂ →L[ℝ] P₂ => V y) Q₀.adjoint_comp_self
    have dR (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt R (-(R t).comp (M a t)) I t := by
      have dm := inverseFlowJacobian_hasDerivWithinAt_of_jacobian (dF a t ht) (hUnit a t ht)
      simpa only [R,mul_def,zero_comp,zero_add,comp_neg,comp_assoc] using
        (hasDerivWithinAt_const t I Q₀.toContinuousLinearMap.adjoint).clm_comp dm
    have read : ∀ᵐ t ∂timeMeasure L, traceExtension hL.le (Q a) t ((z : Graph L P₂).snd t) = u a t := by
      filter_upwards [hAmp,MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t h ht
      have inside : t ∈ I := Ioc_subset_Icc_self ht
      rw [traceExtension,projIcc_of_mem hL.le inside,(frame a ⟨t,inside⟩).1]
      exact h
    have hm (t : ℝ) (ht : t ∈ I) : m a t ≠ 0 := ((rates.2.2 a t ht).2.2.2.2.2 m₀ hn).2.1
    have qRate (t : I) : Q₁ a t = (M a t).comp (Q a t) :=
      ((frame a t).2.2.2.1).trans (by rw [(frame a t).2.2.1]; rfl)
    obtain ⟨W,_,mean,readback⟩ := exists_leadingHistory_actualNormalizedTrace hL hP (Q a) (Q₁ a)
      (M a) (m a) (u a) R z ξ z₀ zL qRate (fiber a) hLeft hm
      (fun t ht => (orth t ht).2) (fun t => (frame a t).2.2.2.2.2.2) dR
      (fun t ht => (du t ht).hasDerivWithinAt) read
    exact ⟨W,mean,readback⟩
  choose W hMean hRead using each
  refine ⟨Q,Q₁,V,W,hQ,hQ₁,hV,hMean,?_⟩
  intro a t
  have h := frame a t
  exact ⟨h.1,h.2.2.2.1.trans (by rw [h.2.2.1]; rfl),h.2.2.1,h.2.2.2.2.1,fiber a t,hRead a t⟩

end ChaplyginBlowup.Seed
