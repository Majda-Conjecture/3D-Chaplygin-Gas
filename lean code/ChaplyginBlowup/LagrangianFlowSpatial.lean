import ChaplyginBlowup.SmoothSlabOperator
import ChaplyginBlowup.LagrangianCoefficientSmoothness
import ChaplyginBlowup.TimeBochnerWeakDerivative

/-! The true flow differential, inverse, and velocity gradient on spatial (L²). -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Uniform bounds on the field and its first two actual time derivatives. -/
def HasBoundedTimeDerivativesOnSlab (T : ℝ) (f : SpaceTime → Space →L[ℝ] Space) : Prop :=
  ∃ C D K : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ K ∧
    (∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖f z‖ ≤ C) ∧
    (∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1, 0) f z‖ ≤ D) ∧
    ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1, 0) (directional (1, 0) f) z‖ ≤ K

theorem exists_spatialOperators_of_boundedTimeDerivatives {T : ℝ}
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {f : SpaceTime → Space →L[ℝ] Space} (hf : ContDiffOn ℝ ∞ f O)
    (hb : HasBoundedTimeDerivativesOnSlab T f) :
    ∃ A B : ℝ → SpatialL2 →L[ℝ] SpatialL2,
      ContinuousOn A (Icc 0 T) ∧ ContinuousOn B (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt A (B t) t) ∧
      ∀ t ∈ Icc 0 T, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space),
        A t u a = f (t,a) (u a) ∧ B t u a = directional (1, 0) f (t,a) (u a) := by
  obtain ⟨C,D,K,hC,hD,hK,h0,h1,h2⟩ := hb
  obtain ⟨A,B,hAc,hBc,hDer,_,hRep⟩ :=
    exists_spatialOperators_from_smooth_field hC hD hK hO hSlab hf h0 h1 h2
  exact ⟨A,B,hAc,hBc,hDer,hRep⟩

/-- The actual flow operators and their pointwise action at each regular time. -/
structure FlowSpatialFamily (T : ℝ) (X v : SpaceTime → Space) where
  forward : ℝ → SpatialL2 →L[ℝ] SpatialL2
  inverse : ℝ → SpatialL2 →L[ℝ] SpatialL2
  gradient : ℝ → SpatialL2 →L[ℝ] SpatialL2
  gradientTimeDerivative : ℝ → SpatialL2 →L[ℝ] SpatialL2
  forward_continuous : ContinuousOn forward (Icc 0 T)
  inverse_continuous : ContinuousOn inverse (Icc 0 T)
  gradient_continuous : ContinuousOn gradient (Icc 0 T)
  gradientTimeDerivative_continuous : ContinuousOn gradientTimeDerivative (Icc 0 T)
  gradient_derivative : ∀ t ∈ Ioo 0 T, HasDerivAt gradient (gradientTimeDerivative t) t
  forward_derivative : ∀ t ∈ Ioo 0 T, HasDerivAt forward (gradient t * forward t) t
  inverse_derivative : ∀ t ∈ Ioo 0 T, HasDerivAt inverse (-(inverse t * gradient t)) t
  inverse_mul_forward : ∀ t ∈ Icc 0 T, inverse t * forward t = 1
  forward_mul_inverse : ∀ t ∈ Icc 0 T, forward t * inverse t = 1
  forward_ae : ∀ t ∈ Icc 0 T, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space),
    forward t u a = velocityJacobian X (t,a) (u a)
  inverse_ae : ∀ t ∈ Icc 0 T, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space),
    inverse t u a = inverseFlowJacobian X (t,a) (u a)
  gradient_ae : ∀ t ∈ Icc 0 T, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space),
    gradient t u a = velocityJacobian v (flowLift X (t,a)) (u a)
  gradientTimeDerivative_ae : ∀ t ∈ Icc 0 T, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space),
    gradientTimeDerivative t u a = materialDerivative v (velocityJacobian v) (flowLift X (t,a)) (u a)

set_option maxHeartbeats 3500000 in
/-- A true smooth background flow with bounded time derivatives gives the
operator family used by the forward and inverse Piola time graphs. -/
theorem exists_flowSpatialFamily {T : ℝ} {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hunit : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hFw : HasBoundedTimeDerivativesOnSlab T (velocityJacobian X))
    (hIp : HasBoundedTimeDerivativesOnSlab T (inverseFlowJacobian X))
    (hGd : HasBoundedTimeDerivativesOnSlab T (velocityJacobian v ∘ flowLift X)) :
    Nonempty (FlowSpatialFamily T X v) := by
  let K := velocityJacobian X
  let N := inverseFlowJacobian X
  let A₀ := velocityJacobian v ∘ flowLift X
  have hKsm : ContDiffOn ℝ ∞ K O := velocityJacobian_contDiffOn hO hX
  have hNsm : ContDiffOn ℝ ∞ N O := inverseFlowJacobian_contDiffOn hO hX hunit
  have hAsm : ContDiffOn ℝ ∞ A₀ O :=
    (velocityJacobian_contDiffOn hU hv).comp (contDiff_fst.contDiffOn.prodMk hX) hmap
  obtain ⟨F,F',hF,_,hDF,hFr⟩ := exists_spatialOperators_of_boundedTimeDerivatives hO hSlab hKsm hFw
  obtain ⟨P,P',hP,_,hDP,hPr⟩ := exists_spatialOperators_of_boundedTimeDerivatives hO hSlab hNsm hIp
  obtain ⟨A,A',hA,hAc',hDA,hAr⟩ := exists_spatialOperators_of_boundedTimeDerivatives hO hSlab hAsm hGd
  have hFre (t : ℝ) (ht : t ∈ Icc 0 T) (u : SpatialL2) :
      ∀ᵐ a ∂(volume : Measure Space), F t u a = K (t,a) (u a) := (hFr t ht u).mono fun _ h => h.1
  have hPre (t : ℝ) (ht : t ∈ Icc 0 T) (u : SpatialL2) :
      ∀ᵐ a ∂(volume : Measure Space), P t u a = N (t,a) (u a) := (hPr t ht u).mono fun _ h => h.1
  have hAre (t : ℝ) (ht : t ∈ Icc 0 T) (u : SpatialL2) :
      ∀ᵐ a ∂(volume : Measure Space), A t u a = A₀ (t,a) (u a) := (hAr t ht u).mono fun _ h => h.1
  have hAre' (t : ℝ) (ht : t ∈ Icc 0 T) (u : SpatialL2) :
      ∀ᵐ a ∂(volume : Measure Space),
        A' t u a = materialDerivative v (velocityJacobian v) (flowLift X (t,a)) (u a) := by
    filter_upwards [hAr t ht u] with a ha
    have ho := hSlab (show (t,a) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨ht, mem_univ _⟩)
    have h := hasDerivAt_flowLift hO hU hX hmap hflow (velocityJacobian_contDiffOn hU hv) ho
    have h' := hasDerivAt_timeSlice (z := (t,a))
      ((hAsm.contDiffAt (hO.mem_nhds ho)).differentiableAt (by simp))
    exact ha.2.trans (congrArg (fun M : Space →L[ℝ] Space => M (u a)) (h'.deriv.symm.trans h.deriv))
  have hNdiff (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      directional (1,0) N (t,a) = -(N (t,a) * A₀ (t,a)) := by
    have ho := hSlab (show (t,a) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨ht, mem_univ _⟩)
    have h := inverseFlowJacobian_hasDerivAt hO hU hX hv hmap hflow ho (hunit _ ho)
    have h' := hasDerivAt_timeSlice (z := (t,a))
      ((hNsm.contDiffAt (hO.mem_nhds ho)).differentiableAt (by simp))
    exact h'.deriv.symm.trans h.deriv
  have hJacD (t : ℝ) (ht : t ∈ Icc 0 T) : F' t = A t * F t := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hFr t ht u, hAre t ht (F t u)] with a ha hAu
    change F' t u a = A t (F t u) a
    rw [ha.2, hAu, ha.1,
      flowJacobian_time hO hU hX hv hmap hflow (hSlab ⟨ht, mem_univ a⟩)]
    rfl
  have hInvD (t : ℝ) (ht : t ∈ Icc 0 T) : P' t = -(P t * A t) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hPr t ht u, hPre t ht (A t u), hAre t ht u,
      Lp.coeFn_neg (P t (A t u))] with a ha hp hAu hn
    change P' t u a = (-(P t (A t u))) a
    change (-(P t (A t u))) a = - (P t (A t u)) a at hn
    rw [ha.2, hn, hp, hAu, hNdiff t ht a, neg_apply, mul_apply_eq_comp]
  have hPF (t : ℝ) (ht : t ∈ Icc 0 T) : P t * F t = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hPre t ht (F t u), hFre t ht u] with a hPa hFa
    change P t (F t u) a = u a
    rw [hPa, hFa]
    change (Ring.inverse (K (t,a)) * K (t,a)) (u a) = u a
    rw [Ring.inverse_mul_cancel _ (hunit _ (hSlab ⟨ht, mem_univ a⟩)), one_apply_eq_self]
  have hFP (t : ℝ) (ht : t ∈ Icc 0 T) : F t * P t = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hFre t ht (P t u), hPre t ht u] with a hFa hPa
    change F t (P t u) a = u a
    rw [hFa, hPa]
    change (K (t,a) * Ring.inverse (K (t,a))) (u a) = u a
    rw [Ring.mul_inverse_cancel _ (hunit _ (hSlab ⟨ht, mem_univ a⟩)), one_apply_eq_self]
  exact ⟨⟨F,P,A,A',hF,hP,hA,hAc',hDA,
    fun t ht => hJacD t (Ioo_subset_Icc_self ht) ▸ hDF t ht,
    fun t ht => hInvD t (Ioo_subset_Icc_self ht) ▸ hDP t ht,
    hPF,hFP,hFre,hPre,hAre,hAre'⟩⟩

end ChaplyginBlowup.Acoustic
