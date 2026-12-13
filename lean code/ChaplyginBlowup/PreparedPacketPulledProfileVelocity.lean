import ChaplyginBlowup.OuterSeedPulledProfileVelocity

/-! Read the leading transverse velocity in the labels of the same
transported phase on the closed physical slab. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

theorem preparedPacket_pulledLeadingVelocity_perpendicular {T : ℝ}
    (Φ : ℝ → Space ≃ₜ Space) (φ : SpaceTime → ℝ) (normal : SpaceTime → Space)
    (l : Space →L[ℝ] ℝ) (V : ℕ → SoundProfile) :
    let I := Icc (0:ℝ) T
    let X (z : SpaceTime) := Φ z.1 z.2
    (∀ t : I, Differentiable ℝ (Φ t : Space → Space)) →
    (∀ t : I, Differentiable ℝ ((Φ t).symm : Space → Space)) →
    (∀ (t : I) y, φ (t,X (t,y)) = l y) →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) →
    (∀ (t : I) x θ, ⟪normal (t,x),(V 1 ((t,x),θ)).fst⟫ = 0) →
    ∀ (t : I) q, l (seedPulledProfileVelocity X V 1 t q) = 0 := by
  intro I X hX hY hφ hNormal hLead t q
  have hF : (fun y => φ (t,y)) = l ∘ ((Φ t).symm : Space → Space) := by
    funext y
    have h := hφ t ((Φ t).symm y)
    change φ (t,Φ t ((Φ t).symm y)) = l ((Φ t).symm y) at h
    rwa [(Φ t).apply_symm_apply] at h
  let x := X (t,q.1)
  have hJac := inverseFlowJacobian_eq_fderiv_symm Φ t q.1 (hX t) (hY t)
  have hd := l.hasFDerivAt.comp x (hY t x).hasFDerivAt
  rw [← hF] at hd
  have hEq := hd.unique (hNormal t x)
  let w := (V 1 ((t,x),q.2)).fst
  change l (inverseFlowJacobian X (t,q.1) w) = 0
  rw [hJac]
  exact (congrArg (fun A : Space →L[ℝ] ℝ => A w) hEq).trans (hLead t x q.2)

end ChaplyginBlowup.Seed
