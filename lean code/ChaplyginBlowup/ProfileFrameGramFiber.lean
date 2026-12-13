import ChaplyginBlowup.ProfileLagrangianFlowDifferentials
import ChaplyginBlowup.ProfileMixedJetBudget
import ChaplyginBlowup.GramInverseFrameBound

/-! The actual transverse frame inherits a uniform lower bound from
the inverse flow, which also bounds its Gram inverse. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1150000 in
theorem profile_transverseFrame_gramBound_of_inverseFlow {T a r H : ℝ} (hT : 0 < T)
    (X Y v : SpaceTime → Space) (R : E →ₗᵢ[ℝ] Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    ProfileMixedJetBound T (velocityJacobian Y ∘ flowLift X) 0 a r H →
    let Q (t : I) (x : Space) := (velocityJacobian X (t,x)).comp R.toContinuousLinearMap
    let K := max 1 H
    ∀ (t : I) (x : Space), (∀ z, ‖z‖ ≤ K*‖Q t x z‖) ∧
      IsUnit (gramOperator (Q t x)) ∧ ‖Ring.inverse (gramOperator (Q t x))‖ ≤ K^2 := by
  intro I S hX hY hv hPath hYX hXY hBudget Q K t x
  obtain ⟨_,_,_,hDiff⟩ := profile_lagrangianFlowDifferentials hT X Y v hX hY hv hPath hYX hXY
  let G := velocityJacobian Y (flowLift X (t,x))
  let F := velocityJacobian X (t,x)
  have hGF : G * F = 1 := (hDiff t x).2.1
  have hG : ‖G‖ ≤ H := by
    have hh := (profileMixedJetBound_zero_iff.mp hBudget) t x 0
    simpa [G,Function.comp_apply,norm_iteratedFDeriv_zero,weight] using hh
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hFiber (z : E) : ‖z‖ ≤ K*‖Q t x z‖ := by
    have he : G (Q t x z) = R z := congrArg (fun A : Space →L[ℝ] Space => A (R z)) hGF
    calc
      _ = ‖G (Q t x z)‖ := by rw [he,R.norm_map]
      _ ≤ ‖G‖*‖Q t x z‖ := G.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hG.trans (le_max_right _ _)) (norm_nonneg _)
  exact ⟨hFiber,gramOperator_isUnit_and_inverse_norm_le_of_frameBound (Q t x) hK hFiber⟩

end ChaplyginBlowup.Ray
