import ChaplyginBlowup.RayClosedHistoryCoordinates
import ChaplyginBlowup.RayHistoryActivationOnClosedInterval
import ChaplyginBlowup.RayHistoryFixedCarrierBounds
import ChaplyginBlowup.RayHistoryFixedCarrierReference
import ChaplyginBlowup.TimeH1TraceInjective

/-! Pull the actual physical minimizer back to the fixed label plane,
with the weak time derivative and the quantitative stationary action. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev Acoustic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 13000000 in
theorem IsTransverseH1History.to_fixed_carrier
    {X v : SpaceTime → Space} {a m₀ : Space} {T C D Kcap : ℝ}
    {H : ℝ → Space →L[ℝ] Space} {u : ℝ → Space}
    (hT : 0 < T) (hC : 0 < C) (hD : 0 ≤ D) (hKcap : 0 ≤ Kcap)
    (hH : ContinuousOn H (Icc 0 T)) (Q : E →ₗᵢ[ℝ] Space) (ξT : E)
    (onto : ∀ y : Space, ⟪m₀,y⟫_ℝ = 0 → ∃ ξ, Q ξ = y)
    (tangent : ∀ ξ, ⟪m₀,Q ξ⟫_ℝ = 0) :
    let F (t : ℝ) := velocityJacobian X (t,a)
    let M (t : ℝ) := velocityJacobian v (flowLift X (t,a))
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
    let K := 2*(1+T^2)*(C*(1+D*T))^2
    (∀ t ∈ Icc 0 T, IsUnit (F t)) →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt F (M t*F t) (Icc 0 T) t) →
    ContinuousOn M (Icc 0 T) →
    (∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ C ∧ ‖M t‖ ≤ D) →
    (∀ t ∈ Icc 0 T, ‖F t‖ ≤ Kcap ∧ ‖M t*F t‖ ≤ Kcap ∧ ‖H t‖ ≤ Kcap) →
    (∀ w : H1 (E := Space) T, trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w) →
    IsTransverseH1History hT hH M m (F T (Q ξT)) u →
    ∃ (lift : H1 (E := E) T →L[ℝ] H1 (E := Space) T) (ξ : H1 (E := E) T),
      (∀ y : H1 (E := E) T,
        (∀ t : Icc (0:ℝ) T, trace hT (lift y) t = F t (Q (trace hT y t))) ∧
        (((lift y : Graph T Space).fst : ℝ → Space) =ᵐ[timeMeasure T]
          fun t => F t (Q ((y : Graph T E).fst t))) ∧
        (((lift y : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
          fun t => M t (F t (Q ((y : Graph T E).fst t)))+F t (Q ((y : Graph T E).snd t))) ∧
        (trace hT y (leftEndpoint hT.le) = 0 → K⁻¹*‖y‖^2 ≤ historyForm hT hH (lift y) (lift y))) ∧
      trace hT ξ (leftEndpoint hT.le) = 0 ∧ trace hT ξ (rightEndpoint hT.le) = ξT ∧
      (∀ᵐ t ∂timeMeasure T, F t (Q ((ξ : Graph T E).snd t)) = u t) ∧
      (∀ y : H1 (E := E) T, trace hT y (leftEndpoint hT.le) = 0 →
        trace hT y (rightEndpoint hT.le) = 0 → historyForm hT hH (lift ξ) (lift y) = 0) ∧
      ‖ξ‖ ≤ K*(Kcap^2*(1+T)^2+Kcap^3*T^2)*(‖ξT‖/Real.sqrt T) := by
  intro F M m K invertible dF continuousM inverseBound bound hAction history
  obtain ⟨η,w,left,right,dη,du,orth,tr,_,boundary,_⟩ := history
  let A (t : ℝ) := (F t).comp Q.toContinuousLinearMap
  let dA (t : ℝ) := (M t*F t).comp Q.toContinuousLinearMap
  let R (t : ℝ) := Q.toContinuousLinearMap.adjoint.comp (inverseFlowJacobian X (t,a))
  have continuousF : ContinuousOn F (Icc 0 T) := fun t ht => (dF t ht).continuousWithinAt
  have continuousA : ContinuousOn A (Icc 0 T) := continuousF.clm_comp continuousOn_const
  have continuousDA : ContinuousOn dA (Icc 0 T) :=
    (continuousM.clm_comp continuousF).clm_comp continuousOn_const
  have dA₀ (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt A ((M t).comp (A t)) t := by
    have df := (dF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa only [A,mul_def,comp_zero,add_zero,comp_assoc] using
      df.clm_comp (hasDerivAt_const t Q.toContinuousLinearMap)
  have normQ (V : Space →L[ℝ] Space) : ‖V.comp Q.toContinuousLinearMap‖ ≤ ‖V‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg V) Q.norm_toContinuousLinearMap_le)
  have capR (t : ℝ) (ht : t ∈ Icc 0 T) : ‖R t‖ ≤ C := (opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (by
      simpa only [LinearIsometryEquiv.norm_map] using Q.norm_toContinuousLinearMap_le)).trans
      (inverseBound t ht).1)
  have inverse (t : ℝ) (ht : t ∈ Icc 0 T) (z : E) : R t (A t z) = z := by
    have h := congrArg (fun V : Space →L[ℝ] Space => V (Q z)) (Ring.inverse_mul_cancel _ (invertible t ht))
    change inverseFlowJacobian X (t,a) (F t (Q z)) = Q z at h
    change Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (t,a) (F t (Q z))) = z
    rw [h]
    exact congrArg (fun V : E →L[ℝ] E => V z) Q.adjoint_comp_self
  obtain ⟨lift,liftTrace⟩ := exists_historyFixedCarrierMap hT hC hD A R M H
    continuousA continuousM hH dA₀ capR (fun t ht => (inverseBound t ht).2) inverse hAction
  obtain ⟨ξ,ξLeft,ξRight,_,_,recover,derivative⟩ :=
    history_fixedCarrier_coordinates_of_closed_flow_rates hT invertible dF Q onto left ξT right dη
      (fun t ht => (du t ht).continuousAt.continuousWithinAt) orth
  have lift_eq : lift ξ = w := by
    apply H1_eq_of_trace_eq hT
    apply ContinuousMap.ext
    intro t
    rw [(liftTrace ξ).1,tr]
    exact recover t
  have station (y : H1 (E := E) T) (left : trace hT y (leftEndpoint hT.le) = 0)
      (right : trace hT y (rightEndpoint hT.le) = 0) : historyForm hT hH (lift ξ) (lift y) = 0 := by
    have atLeft : trace hT (lift y) (leftEndpoint hT.le) = 0 := by rw [(liftTrace y).1,left,map_zero]
    have atRight : trace hT (lift y) (rightEndpoint hT.le) = 0 := by rw [(liftTrace y).1,right,map_zero]
    have plane (t : Icc (0:ℝ) T) : ⟪m t,trace hT (lift y) t⟫_ℝ = 0 := by
      rw [(liftTrace y).1]
      exact (transportedPhaseCovector_pairing (invertible t t.property) m₀ (Q (trace hT y t))).trans (tangent _)
    rw [lift_eq,boundary (lift y) atLeft plane,atRight,inner_zero_right]
  have abs (y : H1 (E := E) T) (zero : trace hT y (leftEndpoint hT.le) = 0) :
      |historyForm hT hH (lift ξ) (lift y)| ≤
        (Kcap^2*(1+T)^2+Kcap^3*T^2)*‖(ξ : Graph T E).snd‖*‖(y : Graph T E).snd‖ :=
    historyForm_fixedCarrier_abs_le hT hKcap A dA H continuousA continuousDA hH
      (fun t ht => (normQ _).trans (bound t ht).1)
      (fun t ht => (normQ _).trans (bound t ht).2.1) (fun t ht => (bound t ht).2.2)
      lift (fun y => ⟨(liftTrace y).2.1,(liftTrace y).2.2.1⟩) ξ y ξLeft zero
  refine ⟨lift,ξ,fun y => ⟨(liftTrace y).1,(liftTrace y).2.1,(liftTrace y).2.2.1,
    (liftTrace y).2.2.2.2⟩,ξLeft,ξRight,derivative,station,?_⟩
  exact history_fixedCarrier_reference_bound hT (by dsimp only [K]; positivity) (by positivity)
    hH lift ξ ξT ξLeft ξRight station ((liftTrace ξ).2.2.2.2 ξLeft) abs

end ChaplyginBlowup.Ray
