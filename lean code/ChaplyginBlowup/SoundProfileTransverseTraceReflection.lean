import ChaplyginBlowup.TransverseHistoryUniqueness
import ChaplyginBlowup.SoundProfileTransverseForceTrace
import ChaplyginBlowup.TransverseEvolutionFromFrameTraces
import ChaplyginBlowup.SoundProfileReflection

/-! The physical transverse profile has the reflection of the actual
normalized source. The same closed history condition fixes the reflected
trace, including when the history window has length zero. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Angle Ray EulerLinearDuhamel

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 42000000 in
theorem closedProfileTransverse_reflect_of_actual_frameTrace {T C Kf L p : ℝ}
    (hT : 0 < T) (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) {O K : Set Space} (hO : IsOpen O) (hKO : K ⊆ O)
    (X Y m : SpaceTime → Space) (R : SoundProfile)
    (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)) (V H : Space → Trace T (Space →L[ℝ] Space))
    (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := O ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ R Ω →
    (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ (t : I) y, X (t,-y) = -X (t,y)) → (∀ y ∈ K, -y ∈ K) →
    (∀ z ∈ S, m (soundSpaceReflect z) = m z) →
    (∀ w ∈ Ω, R (soundProfileInputReflect w) = soundStateReflect (R w)) →
    (∀ z ∈ S, Function.Periodic (fun β => R (z,β)) p ∧ averageOf p (fun β => R (z,β)) = 0) →
    (∀ (t : I) y, y ∉ K → ∀ θ, R ((t,X (t,y)),θ) = 0) →
    (∀ t ∈ I, ∀ y ∈ O, m (t,X (t,y)) ≠ 0) →
    (∀ y ∈ K, ∀ t : I, Q (-y) t = Q y t ∧ Q₁ (-y) t = Q₁ y t) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → Q₁ y t = (V y t).comp (Q y t)) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → HasDerivWithinAt (traceExtension hT.le (Q y)) (Q₁ y t) I (t:ℝ)) →
    (∀ y ∈ O, ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension hT.le (Q₁ y))
      (-((traceExtension hT.le (H y) t).comp (traceExtension hT.le (Q y) t))) t) →
    (∀ y ∈ O, ∀ (t : I), t ≤ s → ‖V y t‖ ≤ L) →
    (∀ y ∈ O, ∀ (t : I), t ≤ s → ∀ u, ⟪H y t u,u⟫ ≤ C*‖u‖^2) →
    (∀ y ∈ O, ∀ (t : I) u, ‖u‖ ≤ Kf*‖Q y t u‖) →
    (∀ x ∈ D, (0 < (s:ℝ) → totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) →
    (∀ y ∈ O, ∀ (t : I) θ,
      let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
      let z : SpaceTime := (t,X (t,y))
      HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
        ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)-P (phaseTransverse (m z) (R (z,θ)).fst)) I (t:ℝ)) →
    (∀ y ∈ O, ∀ (t : I) θ, κ ((t,X (t,y)),θ) = Q y t (W (y,θ) t)) →
    (∀ (t : I) y, y ∉ K → ∀ θ, κ ((t,X (t,y)),θ) = 0) →
    ∀ w ∈ Ω, κ (soundProfileInputReflect w) = -κ w := by
  intro I S Ω D hX hm hR hXY hXOdd hKNeg hmEven hRSym hRAng hROff hNz hQEven hFrame hD hD₁ hV hH hFiber
    hWindow hRate hRead hOff
  obtain ⟨f,_,_,hForce,_⟩ := exists_closedProfileTransverseForceTrace (K := K) hT X m R hO hX hm hR hNz hRAng
    (fun t ht => hROff ⟨t,ht⟩)
  have hWsym (y : Space) (hy : y ∈ K) (θ : ℝ) : W (-y,-θ) = -W (y,θ) := by
    have hyO := hKO hy
    have hyNeg := hKO (hKNeg y hy)
    have hyt : (y,θ) ∈ D := ⟨hyO,mem_univ _⟩
    have hyt' : (-y,-θ) ∈ D := ⟨hyNeg,mem_univ _⟩
    obtain ⟨B,g,E,_,_,_,hData⟩ := exists_transverseEvolution_of_frameTraces hT.le hKf (Q y) (Q₁ y) (f (y,θ)) (hFiber y hyO)
    have hforce (t : I) : f (-y,-θ) t = -(f (y,θ) t) := by
      rw [hForce _ hyt' t,hForce _ hyt t]
      let z : SpaceTime := (t,X (t,y))
      have hz : z ∈ S := ⟨t.property,mem_univ _⟩
      have he : ((t:ℝ),X (t,-y)) = soundSpaceReflect z := Prod.ext rfl (hXOdd t y)
      have hRs := congrArg Prod.fst (hRSym (z,θ) ⟨hz,mem_univ _⟩)
      change (R (soundSpaceReflect z,-θ)).fst = -(R (z,θ)).fst at hRs
      change -phaseTransverse (m ((t:ℝ),X (t,-y))) (R (((t:ℝ),X (t,-y)),-θ)).fst =
        -(-phaseTransverse (m z) (R (z,θ)).fst)
      rw [he,hmEven z hz,hRs,map_neg]
    let w' := -W (-y,-θ)
    have hRate₀ (t : I) : HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
        (B t (W (y,θ) t)+g t) I (t:ℝ) := by
      have ht := hRate y hyO t θ
      let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
      change HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
        ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)-
          P (phaseTransverse (m (t,X (t,y))) (R ((t,X (t,y)),θ)).fst)) I (t:ℝ) at ht
      rw [(hData t).1,(hData t).2,hForce _ hyt t]
      simpa only [map_neg,sub_eq_add_neg] using ht
    have hRate' (t : I) : HasDerivWithinAt (traceExtension hT.le w') (B t (w' t)+g t) I (t:ℝ) := by
      have ht := (hRate (-y) hyNeg t (-θ)).neg
      let P := (Ring.inverse (gramOperator (Q (-y) t))).comp (Q (-y) t).adjoint
      change HasDerivWithinAt (traceExtension hT.le w')
        (-((-(2:ℝ) • P.comp (Q₁ (-y) t)) (W (-y,-θ) t)-
          P (phaseTransverse (m (t,X (t,-y))) (R ((t,X (t,-y)),-θ)).fst))) I (t:ℝ) at ht
      have hF' : -phaseTransverse (m (t,X (t,-y))) (R ((t,X (t,-y)),-θ)).fst = -(f (y,θ) t) :=
        (hForce _ hyt' t).symm.trans (hforce t)
      have hP' : P = (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint := by
        dsimp only [P]
        rw [(hQEven y hy t).1]
      rw [hP',(hQEven y hy t).2] at ht
      apply ht.congr_deriv
      rw [(hData t).1,(hData t).2]
      have hRaw : phaseTransverse (m (t,X (t,-y))) (R ((t,X (t,-y)),-θ)).fst = f (y,θ) t :=
        neg_injective hF'
      rw [hRaw]
      simp only [w',ContinuousMap.neg_apply,map_neg,neg_sub]
      abel
    have hMean (hs : 0 < (s:ℝ)) : totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 w')) =
        totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W (y,θ)))) := by
      rw [(hWindow _ hyt).1 hs]
      change totalTimeIntegral s.property.1 (traceToLp s.property.1
        (-(restrictTrace s.property.2 (W (-y,-θ))))) = 0
      rw [map_neg,map_neg,(hWindow _ hyt').1 hs,neg_zero]
    have hEq := transverseTrace_eq_of_same_prescribedHistory hT s hC hKf hL hGap (Q y) (Q₁ y) (V y) (H y) B E
      g w' (W (y,θ)) (hFrame y hyO) (hD y hyO) (hD₁ y hyO) (hV y hyO) (hH y hyO) (fun t _ => hFiber y hyO t)
      (fun t _ => (hData t).1) hMean (fun hs => by
        change -W (-y,-θ) s = W (y,θ) s
        rw [(hWindow _ hyt').2 hs,(hWindow _ hyt).2 hs,neg_zero]) hRate' hRate₀
    exact neg_eq_iff_eq_neg.mp hEq
  rintro ⟨⟨s₀,x⟩,θ⟩ hw
  let t : I := ⟨s₀,hw.1.1⟩
  let y := Y (t,x)
  have hyx : X (t,y) = x := hXY t x
  have hyx' : X (t,-y) = -x := (hXOdd t y).trans (congrArg Neg.neg hyx)
  change κ (((t:ℝ),-x),-θ) = -κ (((t:ℝ),x),θ)
  rw [← hyx',← hyx]
  by_cases hy : y ∈ K
  · rw [hRead (-y) (hKO (hKNeg y hy)) t (-θ),hRead y (hKO hy) t θ,(hQEven y hy t).1,hWsym y hy θ]
    exact map_neg _ _
  · have hy' : -y ∉ K := fun h => hy (by simpa only [neg_neg] using hKNeg (-y) h)
    rw [hOff t (-y) hy' (-θ),hOff t y hy θ,neg_zero]

end ChaplyginBlowup.Acoustic
