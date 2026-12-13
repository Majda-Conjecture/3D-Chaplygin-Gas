import ChaplyginBlowup.SeedPreparedParticleMapsForPhase
import ChaplyginBlowup.SeedPreparedRayFromCoefficients
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! The phase covector in the seed labels is the fixed initial covector.
The first transverse profile stays in its kernel after pullback by the
actual inverse Jacobian of the seed base flow. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed
open Acoustic

def seedPulledProfileVelocity (X : SpaceTime → Space) (V : ℕ → SoundProfile)
    (j : ℕ) (t : ℝ) (q : Space × ℝ) : Space :=
  inverseFlowJacobian X (t,q.1) (V j ((t,X (t,q.1)),q.2)).fst

private theorem closed_space_slice_smooth {T : ℝ} {F : SpaceTime → Space}
    (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set Space))) (t : Icc 0 T) :
    ContDiff ℝ ∞ (fun x => F (t,x)) := by
  apply contDiffOn_univ.mp
  exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨t.property,mem_univ _⟩)

set_option maxHeartbeats 3500000 in
theorem PreparedFiniteSeedHistory.particle_maps_with_pulled_profiles
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hX₀ : 2 ≤ X₀) (hτ : 0 < τ) (hμ : 0 < μ) (hN : 2 ≤ N) :
    let I := Icc (0:ℝ) (τ/μ)
    let S := I ×ˢ (univ : Set Space)
    let l := innerSL ℝ (axis 0)
    ∃ X Y : SpaceTime → Space, ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
      (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) ∧ (∀ x, X (0,x) = x) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (w.v t (X (t,x))) I t) ∧
      (∀ t ∈ I, ∀ x, φ (t,X (t,x)) = l x) ∧
      (∀ t ∈ I, ∀ x p,
        l (inverseFlowJacobian X (t,x) p) = ⟪m (t,X (t,x)),p⟫_ℝ) ∧
      ∀ t ∈ I, ∀ q, l (seedPulledProfileVelocity X V 1 t q) = 0 := by
  intro I S l
  obtain ⟨X,Y,sX,sY,inv,initial,ode,phase,_⟩ := data.particle_maps_for_its_phase hX₀ hτ hμ
  have close := data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,geo,_,_,_,_,_,first,_⟩ := close
  have perp := (data.first_ray_from_coefficients hX₀ hτ hμ hN).2
  have read (t : ℝ) (ht : t ∈ I) (x p : Space) :
      l (inverseFlowJacobian X (t,x) p) = ⟪m (t,X (t,x)),p⟫_ℝ := by
    have dx := (closed_space_slice_smooth sX ⟨t,ht⟩).differentiable (by simp)
    have dy := (closed_space_slice_smooth sY ⟨t,ht⟩).differentiable (by simp)
    let F : Space ≃ₜ Space :=
      { toFun := fun y => X (t,y)
        invFun := fun y => Y (t,y)
        left_inv := fun y => (inv t y).1
        right_inv := fun y => (inv t y).2
        continuous_toFun := dx.continuous
        continuous_invFun := dy.continuous }
    have jac : inverseFlowJacobian X (t,x) =
        fderiv ℝ (fun y => Y (t,y)) (X (t,x)) :=
      inverseFlowJacobian_eq_fderiv_symm (fun _ => F) t x dx dy
    have label : (fun y => φ (t,y)) = l ∘ (fun y => Y (t,y)) :=
      funext fun y => phase (t,y) ⟨ht,mem_univ _⟩
    have der := l.hasFDerivAt.comp (X (t,x)) (dy (X (t,x))).hasFDerivAt
    rw [← label] at der
    rw [jac,(geo (t,X (t,x)) ⟨ht,mem_univ _⟩).1,inner_gradient_left,der.fderiv]
    rfl
  refine ⟨X,Y,sX,sY,inv,initial,ode,?_,read,?_⟩
  · intro t ht x
    rw [phase (t,X (t,x)) ⟨ht,mem_univ _⟩,(inv t x).1]
    rfl
  · intro t ht q
    unfold seedPulledProfileVelocity
    rw [read t ht,first,real_inner_smul_right, (perp (t,X (t,q.1)) ⟨ht,mem_univ _⟩).1,mul_zero]

end ChaplyginBlowup.Seed
