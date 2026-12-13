import ChaplyginBlowup.TransverseClosedTraceAngularInvariance
import ChaplyginBlowup.TransversePhysicalJointRegularity
import ChaplyginBlowup.TransversePhysicalSupportedReadout

/-! Read all closed-label properties of the normalized forced solution on
one amplitude. The angle plays no role in the transported frame. -/

noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open Angle TimeSobolev Variational

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 14000000 in
theorem transverse_closedSupportedAmplitude_of_prescribedTrace
    {T C Kf L period : ℝ} (hT : 0 < T) (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) {O K : Set Space} (hO : IsOpen O)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (V H : Space → Trace T (Space →L[ℝ] Space))
    (m : Space → Trace T Space) (f : Space × ℝ → Trace T Space) (W : Space × ℝ → Trace T E) :
    let I := Icc (0:ℝ) T
    let D := O ×ˢ (univ : Set ℝ)
    let S := I ×ˢ D
    let q (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
    let q₁ (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q₁ z.2.1) z.1
    let F (z : ℝ × (Space × ℝ)) := traceExtension hT.le (f z.2) z.1
    let U (x : Space × ℝ) := traceClmApply T (Q x.1) (W x)
    let u (z : ℝ × (Space × ℝ)) := traceExtension hT.le (U z.2) z.1
    ContDiffOn ℝ ∞ Q O → ContDiffOn ℝ ∞ Q₁ O → ContDiffOn ℝ ∞ f D → ContDiffOn ℝ ∞ W D →
    ContDiffOn ℝ ∞ q S → ContDiffOn ℝ ∞ q₁ S → ContDiffOn ℝ ∞ F S →
    (∀ y ∈ O, ∀ t : I, Q₁ y t = (V y t).comp (Q y t)) →
    (∀ y ∈ O, ∀ t : I,
      HasDerivWithinAt (traceExtension hT.le (Q y)) (Q₁ y t) I (t:ℝ)) →
    (∀ y ∈ O, ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension hT.le (Q₁ y))
      (-((traceExtension hT.le (H y) t).comp (traceExtension hT.le (Q y) t))) t) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → ‖V y t‖ ≤ L) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → ∀ a, ⟪H y t a,a⟫ ≤ C*‖a‖^2) →
    (∀ y ∈ O, ∀ t : I, ∀ a, ‖a‖ ≤ Kf*‖Q y t a‖) →
    (∀ y ∈ O, ∀ t : I, m y t ≠ 0) →
    (∀ y ∈ O, ∀ t : I, range (Q y t) = {a : Space | ⟪m y t,a⟫ = 0}) →
    (∀ y ∈ O, Periodic (fun θ => f (y,θ)) period ∧
      (∀ t : I, averageOf period (fun θ => f (y,θ) t) = 0) ∧
      (∀ (t : I) θ, ⟪m y t,f (y,θ) t⟫ = 0) ∧ (y ∉ K → ∀ θ, f (y,θ) = 0)) →
    (∀ x ∈ D, 0 < (s:ℝ) → totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) →
    (∀ x ∈ D, (s:ℝ) = 0 → W x s = 0) →
    (∀ x ∈ D, ∀ t : I, let P := (Ring.inverse (gramOperator (Q x.1 t))).comp (Q x.1 t).adjoint
      HasDerivWithinAt (traceExtension hT.le (W x))
        ((-(2:ℝ) • P.comp (Q₁ x.1 t)) (W x t)+P (f x t)) I (t:ℝ)) →
    ContDiffOn ℝ ∞ u S ∧
      (∀ y ∈ O, y ∉ K → ∀ (t : I) θ, u (t,(y,θ)) = 0) ∧
      ∀ y ∈ O, ∀ t : I,
        Periodic (fun θ => u (t,(y,θ))) period ∧ averageOf period (fun θ => u (t,(y,θ))) = 0 ∧
        ∀ θ, ⟪m y t,u (t,(y,θ))⟫ = 0 ∧ HasDerivWithinAt (fun r => u (r,(y,θ)))
          (amplitudeRhs (V y t) (m y t) (u (t,(y,θ)))+f (y,θ) t) I (t:ℝ) := by
  intro I D S q q₁ F U u hQ hQ₁ hf hW hq hq₁ hF hFrame hD hD₁ hV hH hFiber hm hRange hForce hMean hInit hRate
  have hDopen : IsOpen D := hO.prod isOpen_univ
  let Q' (x : Space × ℝ) := Q x.1
  let Q₁' (x : Space × ℝ) := Q₁ x.1
  have hQ' : ContDiffOn ℝ ∞ Q' D := hQ.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have hQ₁' : ContDiffOn ℝ ∞ Q₁' D := hQ₁.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have hu := (transversePhysical_joint_contDiffOn_of_normalizedRate hT hKf hDopen
    Q' Q₁' f W hQ' hQ₁' hf hW hq hq₁ hF (fun x hx => hFiber x.1 hx.1) hRate).2
  have hu' (z : ℝ × (Space × ℝ)) : u z = q z (traceExtension hT.le (W z.2) z.1) := rfl
  let a (x : Space × ℝ) : E := 0
  have hSupported := transversePhysical_supportedReadout_of_prescribedTrace s hC hKf hL hGap
    (O := D) (K := K ×ˢ (univ : Set ℝ)) Q' Q₁' (V ∘ Prod.fst) (H ∘ Prod.fst) (m ∘ Prod.fst) f a W
    hQ' hQ₁' hf hW (fun x hx => hFrame x.1 hx.1) (fun x hx => hD x.1 hx.1) (fun x hx => hD₁ x.1 hx.1)
    (fun x hx => hV x.1 hx.1) (fun x hx => hH x.1 hx.1) (fun x hx => hFiber x.1 hx.1)
    (fun x hx => hm x.1 hx.1) (fun x hx => hRange x.1 hx.1) (fun x hx t => (hForce x.1 hx.1).2.2.1 t x.2)
    (fun x hx hK => ⟨(hForce x.1 hx.1).2.2.2 (fun hy => hK ⟨hy,mem_univ _⟩) x.2,rfl⟩)
    (fun x hx hs => by simpa only [a,smul_zero] using hMean x hx hs) hInit hRate
  have hRead (x : Space × ℝ) (t : I) : u (t,x) = Q x.1 t (W x t) := by
    simp only [u,U,traceExtension,projIcc_of_mem hT.le t.property,traceClmApply_apply,Subtype.eta]
  refine ⟨hu.congr (fun z _ => (hu' z).symm),?_,?_⟩
  · intro y hy hyK t θ
    have hZero := hSupported.2.1 (y,θ) ⟨hy,mem_univ _⟩ (fun h => hyK h.1)
    change U (y,θ) = 0 at hZero
    simp only [u,hZero,traceExtension,ContinuousMap.zero_apply]
  · intro y hy t
    obtain ⟨G,_,hG⟩ := exists_transverseHistory_gramTrace Q hQ
    have hUnit (r : I) : IsUnit (G y r) := by
      rw [hG]
      exact (gramOperator_isUnit_and_inverse_norm_le_of_frameBound (Q y r) hKf (hFiber y hy r)).1
    let adj : (E →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] E) :=
      ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
    let P := traceOperatorComp T (Ring.inverse (G y)) ((adj.compLeftContinuous ℝ I) (Q y))
    let B := -(2:ℝ) • traceOperatorComp T P (Q₁ y)
    have hP (r : I) : P r = (Ring.inverse (gramOperator (Q y r))).comp (Q y r).adjoint := by
      change ((Ring.inverse (G y)) r).comp (Q y r).adjoint = _
      rw [(timeTrace_isUnit_and_inverse_apply (G y) hUnit).2 r,hG]
    have hB (r : I) : B r = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y r))).comp (Q y r).adjoint).comp (Q₁ y r) := by
      change -(2:ℝ) • (P r).comp (Q₁ y r) = _
      rw [hP]
    have hFamily : MapsTo (fun θ : ℝ => (y,θ)) univ D := fun θ _ => ⟨hy,mem_univ θ⟩
    have hf₀ : Continuous (fun θ => f (y,θ)) := continuousOn_univ.mp
      (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hFamily)
    have hW₀ : Continuous (fun θ => W (y,θ)) := continuousOn_univ.mp
      (hW.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hFamily)
    have hAngular := transverseTrace_angleInvariance_of_frameTraces s hC hKf hL hGap
      (Q y) (Q₁ y) (V y) (H y) B P (fun θ => f (y,θ)) (fun θ => W (y,θ))
      (fun r _ => hFrame y hy r) (fun r _ => hD y hy r) (hD₁ y hy) (hV y hy) (hH y hy)
      (fun r _ => hFiber y hy r) (fun r _ => hB r) hf₀ hW₀ (hForce y hy).1 (hForce y hy).2.1
      (fun hs θ => hMean (y,θ) ⟨hy,mem_univ _⟩ hs)
      (fun hs θ => hInit (y,θ) ⟨hy,mem_univ _⟩ hs)
      (fun θ r => by simpa only [hB r,hP r] using hRate (y,θ) ⟨hy,mem_univ _⟩ r)
    have hEq : (fun θ => u (t,(y,θ))) = fun θ => Q y t (W (y,θ) t) :=
      funext fun θ => hRead (y,θ) t
    refine ⟨?_,?_,?_⟩
    · rw [hEq]
      exact (hAngular.2.2 t).1
    · rw [hEq]
      exact (hAngular.2.2 t).2
    · intro θ
      have h := hSupported.2.2 (y,θ) ⟨hy,mem_univ _⟩ t
      have hReadU : u (t,(y,θ)) = U (y,θ) t := by
        simp only [u,traceExtension,projIcc_of_mem hT.le t.property,Subtype.eta]
      rw [hReadU]
      change ⟪m y t,U (y,θ) t⟫ = 0 ∧ HasDerivWithinAt (traceExtension hT.le (U (y,θ)))
        (amplitudeRhs (V y t) (m y t) (U (y,θ) t)+f (y,θ) t) I (t:ℝ)
      exact h

end ChaplyginBlowup.Ray
