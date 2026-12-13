import ChaplyginBlowup.SoundProfileClosedTransverseSolve
import ChaplyginBlowup.TransverseClosedHistoryHessian
import ChaplyginBlowup.TransverseHistoryExactParticleFlow
import ChaplyginBlowup.SoundProfileTransverseTraceReflection
import ChaplyginBlowup.ClosedParticleFlowReflection

/-! Construct the zero-history transverse profile from the actual
Chaplygin flow, phase normal, and projected oscillatory remainder. -/

noncomputable section

open Set Function ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev Variational

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 11000000 in
theorem exists_closedProfileTransverse_of_actualFlow_with_reflection {T C Kf L p : ℝ}
    (hT : 0 < T) (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) {O K : Set Space} (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    {X Y v m : SpaceTime → Space} {c : SpaceTime → ℝ} {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hFlow : ClosedSlabFlowRegularity T X v) (R : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let S₀ := I ×ˢ O
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := O ×ˢ (univ : Set ℝ)
    let R₀ := (fixedTransverseFrame m₀ hm₀).toContinuousLinearMap
    let e := chaplyginEnthalpy (fun z => (c z)⁻¹)
    let G (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S →
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ R Ω →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ t ∈ Ioo 0 (s:ℝ), ∀ x, momentumResidual (fun z => (c z)⁻¹) v (t,x) = 0) →
    (∀ y ∈ O, ∀ (t : I), m (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ z ∈ S, Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    (∀ (t : I) y, y ∉ K → ∀ θ, R ((t,X (t,y)),θ) = 0) →
    (∀ y ∈ O, ∀ (t : I), t ≤ s → ‖velocityJacobian v (flowLift X (t,y))‖ ≤ L) →
    (∀ y ∈ O, ∀ (t : I), t ≤ s → ∀ a,
      ⟪velocityJacobian G (flowLift X (t,y)) a,a⟫ ≤ C*‖a‖^2) →
    (∀ y ∈ O, ∀ (t : I), ‖inverseFlowJacobian X (t,y)‖ ≤ Kf) →
    ∃ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)) (V H : Space → Trace T (Space →L[ℝ] Space))
      (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space),
      ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q₁ ∧ ContDiffOn ℝ ∞ W D ∧ ContDiffOn ℝ ∞ κ Ω ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (Q z.2) z.1) S₀ ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (Q₁ z.2) z.1) S₀ ∧
      (∀ y (t : I), Q y t = (velocityJacobian X (t,y)).comp R₀ ∧
        Q₁ y t = (V y t).comp (Q y t) ∧ V y t = velocityJacobian v (flowLift X (t,y)) ∧
        H y t = velocityJacobian G (flowLift X (t,y)) ∧
        HasDerivWithinAt (traceExtension hT.le (Q y)) (Q₁ y t) I (t:ℝ)) ∧
      (∀ y t, t ∈ Ioo 0 (s:ℝ) → HasDerivAt (traceExtension hT.le (Q₁ y))
        (-((traceExtension hT.le (H y) t).comp (traceExtension hT.le (Q y) t))) t) ∧
      (∀ y ∈ O, ∀ (t : I), (∀ u, ‖u‖ ≤ Kf*‖Q y t u‖) ∧
        range (Q y t) = {a : Space | ⟪m (t,X (t,y)),a⟫ = 0}) ∧
      (∀ x ∈ D, (0 < (s:ℝ) → totalTimeIntegral s.property.1
        (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧
        ((s:ℝ) = 0 → W x s = 0)) ∧
      (∀ y ∈ O, ∀ (t : I) θ,
        let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
        let z : SpaceTime := (t,X (t,y))
        HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
          ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)-P (phaseTransverse (m z) (R (z,θ)).fst)) I (t:ℝ)) ∧
      (∀ y ∈ O, ∀ (t : I) θ, κ ((t,X (t,y)),θ) = Q y t (W (y,θ) t)) ∧
      (∀ z ∈ S, Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) ∧
      (∀ w ∈ Ω, ⟪m w.1,κ w⟫ = 0) ∧
      (∀ (t : I) y, y ∉ K → ∀ θ, κ ((t,X (t,y)),θ) = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
        materialDerivative v (fun x => κ (x,θ)) z =
          amplitudeRhs (velocityJacobian v z) (m z) (κ (z,θ))-phaseTransverse (m z) (R (z,θ)).fst) ∧
      ((∀ (t : I) y, X (t,-y) = -X (t,y)) →
        (∀ (t : I) x, v (t,-x) = -v (t,x)) →
        (∀ z ∈ S, m (soundSpaceReflect z) = m z) → (∀ y ∈ K, -y ∈ K) →
        (∀ w ∈ Ω, R (soundProfileInputReflect w) = soundStateReflect (R w)) →
        ∀ w ∈ Ω, κ (soundProfileInputReflect w) = -κ w) := by
  intro I S S₀ Ω D R₀ e G hX hY hv hc hm hR hYX hXY hMom hPhase hMean hOff hGrad hCurv hInv
  obtain ⟨Q,Q₁,V,hQ,hQ₁,_,hQj,hQ₁j,hFrame⟩ := exists_transverseClosedFrameTraces_of_actualFlow
    hT hFlow R₀ hm₀ (range_fixedTransverseFrame m₀ hm₀) hX hv
  have hQ₁actual (y : Space) (t : I) : Q₁ y t = (velocityJacobian v (flowLift X (t,y))).comp (Q y t) := by
    rw [(hFrame y t).2.2.2.1,(hFrame y t).2.2.1,Function.comp_apply]
  obtain ⟨H,_,hH,hD₁⟩ := exists_transverseClosedHistoryHessian_of_momentum hT hFlow s hX hv hc hMom R₀
    Q Q₁ (fun y t => (hFrame y t).1) hQ₁actual
  have hFiber (y : Space) (hy : y ∈ O) (t : I) (u : P₂) : ‖u‖ ≤ Kf*‖Q y t u‖ := by
    have hCancel : inverseFlowJacobian X (t,y) (velocityJacobian X (t,y) (R₀ u)) = R₀ u :=
      congrArg (fun A : Space →L[ℝ] Space => A (R₀ u))
        (Ring.inverse_mul_cancel _ (hFlow.jacobian_isUnit t y))
    calc
      ‖u‖ = ‖R₀ u‖ := ((fixedTransverseFrame m₀ hm₀).norm_map u).symm
      _ = ‖inverseFlowJacobian X (t,y) (Q y t u)‖ := by
        rw [(hFrame y t).1]
        change ‖R₀ u‖ = ‖inverseFlowJacobian X (t,y) (velocityJacobian X (t,y) (R₀ u))‖
        rw [hCancel]
      _ ≤ Kf*‖Q y t u‖ := (inverseFlowJacobian X (t,y)).le_of_opNorm_le (hInv y hy t) _
  have hRange (y : Space) (hy : y ∈ O) (t : I) : range (Q y t) = {a : Space | ⟪m (t,X (t,y)),a⟫ = 0} := by
    rw [hPhase y hy t]
    exact (hFrame y t).2.2.2.2.2.2
  have hSmall : S₀ ⊆ S := prod_mono Subset.rfl (subset_univ _)
  obtain ⟨W,κ,hW,hκ,hHist,hRate,hRead,hPeriod,hPerp,hOut,hMat⟩ := exists_closedProfileTransverse_of_frameTraces
    hT s hC hKf hL hGap hO hK hKO X Y v m R Q Q₁ V H hX hY hm hR hFlow.path_rate hYX hXY
    (fun t ht y hy => by rw [hPhase y hy ⟨t,ht⟩]; exact (hFrame y ⟨t,ht⟩).2.2.2.2.2.1)
    hMean (fun t ht => hOff ⟨t,ht⟩) hQ.contDiffOn hQ₁.contDiffOn (hQj.mono hSmall) (hQ₁j.mono hSmall)
    (fun y _ t => (hFrame y t).2.2.1) (fun y _ t => (hFrame y t).2.2.2.1)
    (fun y _ t => (hFrame y t).2.2.2.2.1) (fun y _ t ht => hD₁ y t ht)
    (fun y hy t ht => by rw [(hFrame y t).2.2.1]; exact hGrad y hy t ht)
    (fun y hy t ht a => by rw [hH y t]; exact hCurv y hy t ht a) hFiber hRange
  refine ⟨Q,Q₁,V,H,W,κ,hQ,hQ₁,hW,hκ,hQj.mono hSmall,hQ₁j.mono hSmall,?_,hD₁,
    fun y hy t => ⟨hFiber y hy t,hRange y hy t⟩,hHist,hRate,hRead,hPeriod,hPerp,fun t => hOut t t.property,hMat,?_⟩
  · intro y t
    exact ⟨(hFrame y t).1,(hFrame y t).2.2.2.1,(hFrame y t).2.2.1,hH y t,(hFrame y t).2.2.2.2.1⟩

  · intro hXO hvO hmE hKNeg hRSym
    have hSlice (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F S) (t : I) (x : Space) :
        DifferentiableAt ℝ (fun y : Space => F (t,y)) x := by
      have hPath : ContDiff ℝ ∞ (fun y : Space => ((t:ℝ),y)) := contDiff_const.prodMk contDiff_id
      exact (differentiableOn_univ.mp ((hF.differentiableOn (by simp)).comp
        (hPath.differentiable (by simp)).differentiableOn (fun y _ => ⟨t.property,mem_univ y⟩))) x
    have hQEven (y : Space) (_ : y ∈ K) (t : I) : Q (-y) t = Q y t ∧ Q₁ (-y) t = Q₁ y t := by
      have hQEq : Q (-y) t = Q y t := by
        rw [(hFrame (-y) t).1,(hFrame y t).1]
        change (velocityJacobian X (t,-y)).comp R₀ = (velocityJacobian X (t,y)).comp R₀
        rw [velocityJacobian_reflection_of_odd_slice (hXO t) (hSlice X hX t y)]
      refine ⟨hQEq,?_⟩
      rw [hQ₁actual (-y) t,hQ₁actual y t,hQEq]
      change (velocityJacobian v (t,X (t,-y))).comp (Q y t) = (velocityJacobian v (t,X (t,y))).comp (Q y t)
      rw [hXO t y,velocityJacobian_reflection_of_odd_slice (hvO t) (hSlice v hv t (X (t,y)))]
    exact closedProfileTransverse_reflect_of_actual_frameTrace hT s hC hKf hL hGap hO hKO X Y m R Q Q₁ V H W κ
      hX hm hR hXY hXO hKNeg hmE hRSym hMean hOff
      (fun t ht y hy => by rw [hPhase y hy ⟨t,ht⟩]; exact (hFrame y ⟨t,ht⟩).2.2.2.2.2.1) hQEven
      (fun y _ t _ => (hFrame y t).2.2.2.1) (fun y _ t _ => (hFrame y t).2.2.2.2.1) (fun y _ => hD₁ y)
      (fun y hy t ht => by rw [(hFrame y t).2.2.1]; exact hGrad y hy t ht)
      (fun y hy t ht a => by rw [hH y t]; exact hCurv y hy t ht a) hFiber hHist hRate hRead (fun t => hOut t t.property)

set_option maxHeartbeats 11000000 in
theorem exists_closedProfileTransverse_of_actualFlow {T C Kf L p : ℝ}
    (hT : 0 < T) (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) {O K : Set Space} (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    {X Y v m : SpaceTime → Space} {c : SpaceTime → ℝ} {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hFlow : ClosedSlabFlowRegularity T X v) (R : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let S₀ := I ×ˢ O
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := O ×ˢ (univ : Set ℝ)
    let R₀ := (fixedTransverseFrame m₀ hm₀).toContinuousLinearMap
    let e := chaplyginEnthalpy (fun z => (c z)⁻¹)
    let G (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S →
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ R Ω →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ t ∈ Ioo 0 (s:ℝ), ∀ x, momentumResidual (fun z => (c z)⁻¹) v (t,x) = 0) →
    (∀ y ∈ O, ∀ (t : I), m (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ z ∈ S, Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    (∀ (t : I) y, y ∉ K → ∀ θ, R ((t,X (t,y)),θ) = 0) →
    (∀ y ∈ O, ∀ (t : I), t ≤ s → ‖velocityJacobian v (flowLift X (t,y))‖ ≤ L) →
    (∀ y ∈ O, ∀ (t : I), t ≤ s → ∀ a,
      ⟪velocityJacobian G (flowLift X (t,y)) a,a⟫ ≤ C*‖a‖^2) →
    (∀ y ∈ O, ∀ (t : I), ‖inverseFlowJacobian X (t,y)‖ ≤ Kf) →
    ∃ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)) (V H : Space → Trace T (Space →L[ℝ] Space))
      (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space),
      ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q₁ ∧ ContDiffOn ℝ ∞ W D ∧ ContDiffOn ℝ ∞ κ Ω ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (Q z.2) z.1) S₀ ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (Q₁ z.2) z.1) S₀ ∧
      (∀ y (t : I), Q y t = (velocityJacobian X (t,y)).comp R₀ ∧
        Q₁ y t = (V y t).comp (Q y t) ∧ V y t = velocityJacobian v (flowLift X (t,y)) ∧
        H y t = velocityJacobian G (flowLift X (t,y)) ∧
        HasDerivWithinAt (traceExtension hT.le (Q y)) (Q₁ y t) I (t:ℝ)) ∧
      (∀ y t, t ∈ Ioo 0 (s:ℝ) → HasDerivAt (traceExtension hT.le (Q₁ y))
        (-((traceExtension hT.le (H y) t).comp (traceExtension hT.le (Q y) t))) t) ∧
      (∀ y ∈ O, ∀ (t : I), (∀ u, ‖u‖ ≤ Kf*‖Q y t u‖) ∧
        range (Q y t) = {a : Space | ⟪m (t,X (t,y)),a⟫ = 0}) ∧
      (∀ x ∈ D, (0 < (s:ℝ) → totalTimeIntegral s.property.1
        (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧
        ((s:ℝ) = 0 → W x s = 0)) ∧
      (∀ y ∈ O, ∀ (t : I) θ,
        let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
        let z : SpaceTime := (t,X (t,y))
        HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
          ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)-P (phaseTransverse (m z) (R (z,θ)).fst)) I (t:ℝ)) ∧
      (∀ y ∈ O, ∀ (t : I) θ, κ ((t,X (t,y)),θ) = Q y t (W (y,θ) t)) ∧
      (∀ z ∈ S, Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) ∧
      (∀ w ∈ Ω, ⟪m w.1,κ w⟫ = 0) ∧
      (∀ (t : I) y, y ∉ K → ∀ θ, κ ((t,X (t,y)),θ) = 0) ∧
      ∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
        materialDerivative v (fun x => κ (x,θ)) z =
          amplitudeRhs (velocityJacobian v z) (m z) (κ (z,θ))-phaseTransverse (m z) (R (z,θ)).fst := by
  intro I S S₀ Ω D R₀ e G hX hY hv hc hm hR hYX hXY hMom hPhase hMean hOff hGrad hCurv hInv
  obtain ⟨Q,Q₁,V,H,W,κ,hQ,hQ₁,hW,hκ,hQj,hQ₁j,hFrame,hD₁,hFiber,hHist,hRate,hRead,hPeriod,hPerp,hOut,hMat,_⟩ :=
    exists_closedProfileTransverse_of_actualFlow_with_reflection hT s hC hKf hL hGap hO hK hKO hm₀ hFlow R
      hX hY hv hc hm hR hYX hXY hMom hPhase hMean hOff hGrad hCurv hInv
  exact ⟨Q,Q₁,V,H,W,κ,hQ,hQ₁,hW,hκ,hQj,hQ₁j,hFrame,hD₁,hFiber,hHist,hRate,hRead,hPeriod,hPerp,hOut,hMat⟩

end ChaplyginBlowup.Acoustic
