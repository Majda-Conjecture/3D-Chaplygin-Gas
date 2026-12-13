import ChaplyginBlowup.RayHistoryFixedCarrierBounds
import ChaplyginBlowup.RayFromParticleFlow

/-! The fixed history carrier is mapped by the Jacobian of the actual
initialized particle flow. Its left inverse and transverse constraint are
proved from that same flow, not provided as independent matrices. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem particleFlow_exists_fixedCarrier_historyMap {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a)
    {T C D : ℝ} (hT : 0 < T) (hC : 0 < C) (hD : 0 ≤ D)
    {a m₀ : Space} (hSlab : ∀ t ∈ Icc 0 T, (t,a) ∈ O)
    (Q : E →ₗᵢ[ℝ] Space) (hQ : ∀ z, ⟪m₀,Q z⟫ = 0)
    (H : ℝ → Space →L[ℝ] Space) (hH : ContinuousOn H (Icc 0 T))
    (hInvBound : ∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ C)
    (hMBound : ∀ t ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (t,a))‖ ≤ D)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2-
          ⟪H t (traceExtension hT.le (trace hT w) t),traceExtension hT.le (trace hT w) t⟫) :
    let F (t : ℝ) := velocityJacobian X (t,a)
    let M (t : ℝ) := velocityJacobian v (flowLift X (t,a))
    let K := 2*(1+T^2)*(C*(1+D*T))^2
    ∃ L : H1 (E := E) T →L[ℝ] H1 (E := Space) T,
      ∀ u : H1 (E := E) T,
        (∀ t : Icc (0:ℝ) T, trace hT (L u) t = F t (Q (trace hT u t))) ∧
        (((L u : Graph T Space).fst : ℝ → Space) =ᵐ[timeMeasure T]
          fun t => F t (Q ((u : Graph T E).fst t))) ∧
        (((L u : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
          fun t => M t (F t (Q ((u : Graph T E).fst t)))+F t (Q ((u : Graph T E).snd t))) ∧
        (∀ t : Icc (0:ℝ) T, ⟪transportedPhaseCovector X m₀ (t,a),trace hT (L u) t⟫ = 0) ∧
        ((u : Graph T E) ∈ H10 (E := E) T → (L u : Graph T Space) ∈ H10 (E := Space) T) ∧
        (trace hT u (leftEndpoint hT.le) = 0 → K⁻¹*‖u‖^2 ≤ Ray.historyForm hT hH (L u) (L u)) := by
  intro F M K
  let A (t : ℝ) : E →L[ℝ] Space := (F t).comp Q.toContinuousLinearMap
  let R (t : ℝ) : Space →L[ℝ] E := Q.toContinuousLinearMap.adjoint.comp (inverseFlowJacobian X (t,a))
  have hUnit (t : ℝ) (ht : t ∈ Icc 0 T) : IsUnit (F t) :=
    flowJacobian_isUnit ((hX.contDiffAt (hO.mem_nhds (hSlab t ht))).differentiableAt (by simp))
      (flowDeterminant_pos hO hU hX hv hmap hflow hinit hSlab ht).ne'
  have hF : ContinuousOn F (Icc 0 T) :=
    (velocityJacobian_contDiffOn hO hX).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hSlab
  have hM : ContinuousOn M (Icc 0 T) := fun t ht =>
    (hasDerivAt_flowLift hO hU hX hmap hflow (velocityJacobian_contDiffOn hU hv)
      (hSlab t ht)).continuousAt.continuousWithinAt
  have hA : ContinuousOn A (Icc 0 T) := hF.clm_comp continuousOn_const
  have hAd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt A ((M t).comp (A t)) t := by
    have hf := flowJacobian_hasDerivAt hO hU hX hv hmap hflow (hSlab t (Ioo_subset_Icc_self ht))
    simpa only [A,F,M,mul_def,comp_zero,add_zero,comp_assoc] using
      hf.clm_comp (hasDerivAt_const t Q.toContinuousLinearMap)
  have hR (t : ℝ) (ht : t ∈ Icc 0 T) : ‖R t‖ ≤ C := by
    calc
      _ ≤ ‖Q.toContinuousLinearMap.adjoint‖*‖inverseFlowJacobian X (t,a)‖ := opNorm_comp_le _ _
      _ ≤ 1*‖inverseFlowJacobian X (t,a)‖ := mul_le_mul_of_nonneg_right
        (by simpa only [LinearIsometryEquiv.norm_map] using Q.norm_toContinuousLinearMap_le) (norm_nonneg _)
      _ ≤ C := by simpa only [one_mul] using hInvBound t ht
  have hLeft (t : ℝ) (ht : t ∈ Icc 0 T) (z : E) : R t (A t z) = z := by
    have hi := congrArg (fun B : Space →L[ℝ] Space => B (Q z)) (Ring.inverse_mul_cancel _ (hUnit t ht))
    change inverseFlowJacobian X (t,a) (F t (Q z)) = Q z at hi
    change Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (t,a) (F t (Q z))) = z
    rw [hi]
    exact congrArg (fun B : E →L[ℝ] E => B z) Q.adjoint_comp_self
  have hCo : ∀ w : H1 (E := Space) T, trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ Ray.historyForm hT hH w w := by
    intro w hw
    rw [Ray.historyForm_self_eq_integral]
    exact hCoercive w hw
  obtain ⟨L,hL⟩ := Ray.exists_historyFixedCarrierMap hT hC hD A R M H hA hM hH hAd hR hMBound hLeft hCo
  refine ⟨L,fun u => ⟨(hL u).1,(hL u).2.1,(hL u).2.2.1,?_,(hL u).2.2.2.1,(hL u).2.2.2.2⟩⟩
  intro t
  rw [(hL u).1]
  exact (transportedPhaseCovector_pairing (hUnit t t.property) m₀ (Q (trace hT u t))).trans (hQ _)

end ChaplyginBlowup.Acoustic
