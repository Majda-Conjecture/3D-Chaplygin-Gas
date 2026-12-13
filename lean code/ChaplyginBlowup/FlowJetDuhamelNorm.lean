import ChaplyginBlowup.FlowJacobianEvolution
import ChaplyginBlowup.FlowJetEvolution
import ChaplyginBlowup.FlowPropagatedIntegral
import Mathlib.Topology.Metrizable.Uniformity

/-! Apply the propagated L² bound to the actual variational equation
along the initialized flow. The resulting bound uses the norm of the
two-time propagator, at most `K^2` from the two initialized Jacobians. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Interval

namespace ChaplyginBlowup.Acoustic

open EulerLinearDuhamel TimeSobolev

local notation "Jets " n => ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) Space

private def flowJetPropagator {n : ℕ} (X : SpaceTime → Space) (V : Space → Space)
    (t : ℝ) (z : SpaceTime) : (Jets n) →L[ℝ] (Jets n) :=
  jetPostcomposition (E := Space) n ((velocityJacobian X (t,V z.2)).comp
    (inverseFlowJacobian X (z.1,V z.2)))

private theorem flowJetPropagator_norm_le {n : ℕ} {X : SpaceTime → Space}
    {V : Space → Space} {t K : ℝ} {z : SpaceTime} (hK : 0 ≤ K)
    (hF : ‖velocityJacobian X (t,V z.2)‖ ≤ K)
    (hG : ‖inverseFlowJacobian X (z.1,V z.2)‖ ≤ K) :
    ‖flowJetPropagator (n := n) X V t z‖ ≤ K^2 := by
  unfold flowJetPropagator
  rw [pow_two]
  exact (norm_jetPostcomposition_apply_le _ _).trans ((opNorm_comp_le _ _).trans
    (mul_le_mul hF hG (norm_nonneg _) hK))

private theorem flowLinearPropagator_continuousOn {T : ℝ} {O : Set SpaceTime}
    (hO : IsOpen O) {X : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {V : Space → Space} (hV : Continuous V) (t : Icc (0:ℝ) T) :
    ContinuousOn (fun z : SpaceTime => (velocityJacobian X (t,V z.2)).comp
      (inverseFlowJacobian X (z.1,V z.2))) (Icc (0:ℝ) T ×ˢ (univ : Set Space)) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have hForward : Continuous (fun x => velocityJacobian X (t,V x)) := continuousOn_univ.mp
    ((velocityJacobian_contDiffOn hO hX).continuousOn.comp
      (continuous_const.prodMk hV).continuousOn (fun x _ => hSlab ⟨t.property,mem_univ _⟩))
  have hBackward : ContinuousOn (fun z : SpaceTime => inverseFlowJacobian X (z.1,V z.2)) S :=
    (inverseFlowJacobian_contDiffOn hO hX hInv).continuousOn.comp
      (continuous_fst.prodMk (hV.comp continuous_snd)).continuousOn
      (fun z hz => hSlab ⟨hz.1,mem_univ _⟩)
  exact (hForward.comp continuous_snd).continuousOn.clm_comp hBackward

set_option maxHeartbeats 12600000 in
theorem flowJet_propagatedIntegral {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {V : Space → Space} (hV : Continuous V) (n : ℕ)
    (s t : Icc (0:ℝ) T) {J H : SpaceTime → Jets n}
    (hH : ContinuousOn H (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hD : ∀ (r : Icc (0:ℝ) T) x, HasDerivWithinAt (fun q => J (q,x))
      ((velocityJacobian v (flowLift X (r,V x))).compContinuousMultilinearMap (J (r,x))+H (r,x))
      (Icc (0:ℝ) T) r)
    (hZero : ∀ x, J (s,x) = 0) :
    let P := flowJetPropagator (n := n) X V t
    ContinuousOn P (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ∧
      ∀ x : Space, J (t,x) = ∫ r in (s:ℝ)..(t:ℝ), P (r,x) (H (r,x)) := by
  intro P
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  have hSub : uIcc (s:ℝ) (t:ℝ) ⊆ I := uIcc_subset_Icc s.property t.property
  have hPc : ContinuousOn P S :=
    (jetPostcomposition (E := Space) n).continuous.comp_continuousOn
      (flowLinearPropagator_continuousOn hO hX hInv hSlab hV t)
  refine ⟨hPc,fun x => ?_⟩
  obtain ⟨B,W,hB,hWf,hWg⟩ := exists_flowJacobianEvolution hT hO hU hX hv hMap hFlow hInv
    (V x) (fun r hr => hSlab ⟨hr,mem_univ _⟩)
  let f : C(I,Jets n) :=
    ⟨fun r => H (r,x), continuousOn_univ.mp (hH.comp
      (continuous_subtype_val.prodMk continuous_const).continuousOn (fun r _ => ⟨r.property,mem_univ _⟩))⟩
  have hD' (r : I) : HasDerivWithinAt (fun q => J (q,x))
      (jetPostcomposition (E := Space) n (B r) (J (r,x))+f r) I r := by
    rw [hB r,jetPostcomposition_apply]
    exact hD r x
  have hRead := (W.jetEvolution n).path_duhamel_between f (fun q => J (q,x)) hD' s t
  rw [hZero x,map_zero,zero_add] at hRead
  refine hRead.trans (intervalIntegral.integral_congr fun r hr => ?_)
  have hrI := hSub hr
  simp only [Evolution.transformedForcing,extendPath,traceExtension,projIcc_of_mem hT hrI,
    Evolution.jetEvolution,ContinuousMap.coe_mk,Function.comp_apply,hWf t,hWg ⟨r,hrI⟩,
    flowJetPropagator,jetPostcomposition_apply] <;> rfl

set_option maxHeartbeats 12600000 in
theorem flowJet_lpNorm_le_integral_source {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {V : Space → Space} (hV : Continuous V) (n : ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (s t : Icc (0:ℝ) T) {ν : Measure Space} [SFinite ν] [IsSeparable ν]
    {J H : SpaceTime → Jets n}
    (hH : ContinuousOn H (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hH₂ : MemLp H 2 ((volume.restrict (uIcc (s:ℝ) (t:ℝ))).prod ν))
    (hD : ∀ (r : Icc (0:ℝ) T) x, HasDerivWithinAt (fun q => J (q,x))
      ((velocityJacobian v (flowLift X (r,V x))).compContinuousMultilinearMap (J (r,x))+H (r,x))
      (Icc (0:ℝ) T) r)
    (hZero : ∀ x, J (s,x) = 0) :
    MemLp (fun x => J (t,x)) 2 ν ∧
      lpNorm (fun x => J (t,x)) 2 ν ≤ K^2*∫ r in uIcc (s:ℝ) t, lpNorm (fun x => H (r,x)) 2 ν := by
  classical
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let μ : Measure ℝ := volume.restrict (uIcc (s:ℝ) (t:ℝ))
  let P := flowJetPropagator (n := n) X V t
  have hSub : uIcc (s:ℝ) (t:ℝ) ⊆ I := uIcc_subset_Icc s.property t.property
  have hSmeas : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  obtain ⟨_,hRead⟩ := flowJet_propagatedIntegral hT hO hU hX hv hMap hFlow hInv hSlab hV n s t hH hD hZero
  have hP : AEStronglyMeasurable P (μ.prod ν) := by
    have ht : ∀ᵐ r ∂μ, r ∈ uIcc (s:ℝ) (t:ℝ) := ae_restrict_mem measurableSet_Icc
    have hOn : ∀ᵐ z ∂μ.prod ν, z ∈ S :=
      (Measure.quasiMeasurePreserving_fst.ae ht).mono fun z hz => ⟨hSub hz,mem_univ _⟩
    let A (z : SpaceTime) := (velocityJacobian X (t,V z.2)).comp (inverseFlowJacobian X (z.1,V z.2))
    have hAMeas : AEStronglyMeasurable A (μ.prod ν) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hOn]
      exact (flowLinearPropagator_continuousOn hO hX hInv hSlab hV t).aestronglyMeasurable hSmeas
    exact (jetPostcomposition (E := Space) n).continuous.comp_aestronglyMeasurable hAMeas
  have hPbd (z : SpaceTime) (hz : z.1 ∈ uIcc (s:ℝ) (t:ℝ)) : ‖P z‖ ≤ K^2 :=
    flowJetPropagator_norm_le hK (hF _ ⟨t.property,mem_univ _⟩) (hG _ ⟨hSub hz,mem_univ _⟩)
  have hEq : (fun x => J (t,x)) = fun x => ∫ r in (s:ℝ)..(t:ℝ), P (r,x) (H (r,x)) := funext hRead
  rw [hEq]
  exact lpNorm_propagated_intervalIntegral s t (sq_nonneg K) hP hPbd hH₂

set_option maxHeartbeats 12600000 in
theorem flowJet_norm_le_uniform_source {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {V : Space → Space} (hV : Continuous V) (n : ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (s t : Icc (0:ℝ) T)
    {J H : SpaceTime → Jets n}
    (hH : ContinuousOn H (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hD : ∀ (r : Icc (0:ℝ) T) x, HasDerivWithinAt (fun q => J (q,x))
      ((velocityJacobian v (flowLift X (r,V x))).compContinuousMultilinearMap (J (r,x))+H (r,x))
      (Icc (0:ℝ) T) r)
    (hZero : ∀ x, J (s,x) = 0) {M : ℝ} (hM : 0 ≤ M)
    (hSource : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖H z‖ ≤ M)
    (x : Space) : ‖J (t,x)‖ ≤ K^2*M*T := by
  let P := flowJetPropagator (n := n) X V t
  obtain ⟨_,hRead⟩ := flowJet_propagatedIntegral hT hO hU hX hv hMap hFlow hInv hSlab hV n s t hH hD hZero
  rw [hRead x]
  have ht : |(t:ℝ)-(s:ℝ)| ≤ T :=
    abs_le.mpr ⟨by linarith [t.property.1,s.property.2],by linarith [t.property.2,s.property.1]⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K^2*M) ?_).trans
    (mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg _) hM))
  intro r hr
  have hrI := uIcc_subset_Icc s.property t.property (uIoc_subset_uIcc hr)
  have hP := flowJetPropagator_norm_le (n := n) (V := V) (z := (r,x)) hK
    (hF _ ⟨t.property,mem_univ _⟩) (hG _ ⟨hrI,mem_univ _⟩)
  exact (P (r,x)).le_opNorm _ |>.trans
    (mul_le_mul hP (hSource _ ⟨hrI,mem_univ _⟩) (norm_nonneg _) (sq_nonneg _))

end ChaplyginBlowup.Acoustic
