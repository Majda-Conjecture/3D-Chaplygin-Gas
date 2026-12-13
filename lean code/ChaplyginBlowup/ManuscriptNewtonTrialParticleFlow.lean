import ChaplyginBlowup.ManuscriptNewtonRelativeFlowExistence
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! The prepared flow and its actual relative correction give the
initialized trial flow and the two physical essential-supremum bounds. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem exists_initializedNewtonTrialParticleFlow {T K L : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hL : 0 ≤ L) (hSmall : T*L ≤ 1)
    (Φ₀ : ℝ → Space ≃ₜ Space) (v w : SpaceTime → Space) :
    let X (z : SpaceTime) := Φ₀ z.1 z.2
    let b := newtonRelativeVelocity X w
    ClosedSlabFlowRegularity T X v → (∀ a, X (0,a) = a) →
    ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (Φ₀ t : Space → Space)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ ((Φ₀ t).symm : Space → Space)) →
    (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (Φ₀ t : Space → Space)) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal K) →
    (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ ((Φ₀ t).symm : Space → Space)) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal K) →
    ContDiffOn ℝ 1 b (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => b (t,x))) →
    (∀ j, HasContinuousBoundedSpatialDerivativesTo j (fun (t : Icc (0:ℝ) T) x => b (t,x))) →
    (∀ t ∈ Icc 0 T, ∀ x, ‖velocityJacobian b (t,x)‖ ≤ L) →
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let Z (z : SpaceTime) := Φ z.1 z.2
      (∀ x, Z (0,x) = x) ∧
      (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Z (s,x))
        ((v+w) (t,Z (t,x))) (Icc 0 T) (t:ℝ)) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (Φ t : Space → Space)) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) ∧
      ∀ t : Icc (0:ℝ) T,
        eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal (K*Real.exp 1) ∧
        eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal (K*Real.exp 1) := by
  intro X b hX hInit hV hF hG hKF hKG hb hBS hWords hJac
  have hPoint := flowJacobian_bounds_of_forward_inverse_essSup hK Φ₀ hF hG hKF hKG
  have hRel := exists_newtonRelativeFlow_with_composed_bounds hT hL hSmall hX hInit hV
    (fun t => (hF t).differentiable (by simp)) (fun t x => hPoint (t,x) ⟨t.property,mem_univ x⟩)
    hb hBS hWords hJac
  rcases hRel with ⟨Ψ,_,_,hSlices,hStart,hODE,hFull⟩
  let Φ (t : ℝ) := (Ψ t).trans (Φ₀ t)
  have hΦF (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (Φ t : Space → Space) :=
    (hF t).comp (hSlices t).1
  have hΦG (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ ((Φ t).symm : Space → Space) :=
    (hSlices t).2.comp (hG t)
  have hΦ := forward_inverse_essSup_of_flowJacobian_bounds Φ
    (fun t => (hΦF t).differentiable (by simp)) (fun t => (hΦG t).differentiable (by simp)) hFull
  exact ⟨Φ,hStart,hODE,hΦF,hΦG,hΦ⟩

end ChaplyginBlowup.Acoustic
