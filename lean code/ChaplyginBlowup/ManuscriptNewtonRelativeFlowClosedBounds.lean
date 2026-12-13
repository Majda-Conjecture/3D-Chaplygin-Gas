import ChaplyginBlowup.ManuscriptNewtonRelativeFlow
import ChaplyginBlowup.ClosedSlabFlowFirstJacobianBounds
import ChaplyginBlowup.ClosedSlabJointFlow

/-! The closed-slab composition with the relative flow controls the two
first Jacobians by a fixed multiple of the prepared flow's bounds. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

theorem newtonRelativeFlow_comp_closed_bounds {T K L : ℝ} (hL : 0 ≤ L) (hSmall : T*L ≤ 1)
    {X Y v w : SpaceTime → Space}
    (hX : ClosedSlabFlowRegularity T X v)
    (hY : ClosedSlabFlowRegularity T Y (newtonRelativeVelocity X w))
    (hX₀ : ∀ a, X (0,a) = a) (hY₀ : ∀ a, Y (0,a) = a)
    (hV : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    (hDX : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ (fun y => X (t,y)) x)
    (hDY : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ (fun y => Y (t,y)) x)
    (hK : ∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K)
    (hJac : ∀ t ∈ Icc 0 T, ∀ x, ‖velocityJacobian (newtonRelativeVelocity X w) (t,x)‖ ≤ L) :
    let Z (z : SpaceTime) := X (z.1,Y z)
    (∀ a, Z (0,a) = a) ∧
    (∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => Z (s,a)) ((v+w) (t,Z (t,a)))
      (Icc 0 T) (t:ℝ)) ∧
    ∀ (t : Icc (0:ℝ) T) a, ‖velocityJacobian Z (t,a)‖ ≤ K*Real.exp 1 ∧
      ‖inverseFlowJacobian Z (t,a)‖ ≤ K*Real.exp 1 := by
  intro Z
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let A := v ∘ flowLift X
  have hA : ContinuousOn A S :=
    hV.comp (continuous_fst.continuousOn.prodMk hX.continuous_position)
      (fun z hz => ⟨hz.1,mem_univ (X z)⟩)
  have hRate (t : Icc (0:ℝ) T) a : HasDerivWithinAt (fun s => Z (s,a)) ((v+w) (t,Z (t,a)))
      (Icc 0 T) (t:ℝ) := by
    let u := Y (t,a)
    let b := newtonRelativeVelocity X w (t,u)
    let D := (fst ℝ ℝ Space).smulRight (A (t,u))+
      (velocityJacobian X (t,u)).comp (snd ℝ ℝ Space)
    have hD : HasFDerivWithinAt X D S (t,u) :=
      hasFDerivWithinAt_of_time_and_space (X := fun t x => X (t,x)) (convex_Icc (0:ℝ) T)
        hA (fun s hs x => hX.path_rate ⟨s,hs⟩ x) t.property (hDX t u).hasFDerivAt
    have hPair : HasDerivWithinAt (fun s => (s,Y (s,a))) (1,b) (Icc 0 T) (t:ℝ) :=
      (hasDerivWithinAt_id _ _).prodMk (hY.path_rate t a)
    have hMaps : MapsTo (fun s : ℝ => (s,Y (s,a))) (Icc 0 T) S :=
      fun s hs => ⟨hs,mem_univ (Y (s,a))⟩
    have hd := hD.comp_hasDerivWithinAt (t:ℝ) hPair hMaps
    have hInv : velocityJacobian X (t,u) b = w (t,X (t,u)) := by
      have h := Ring.mul_inverse_cancel (velocityJacobian X (t,u)) (hX.jacobian_isUnit t u)
      exact congrArg (fun J : Space →L[ℝ] Space => J (w (t,X (t,u)))) h
    have hValue : D (1,b) = (v+w) (t,Z (t,a)) := by
      change (1:ℝ) • A (t,u)+velocityJacobian X (t,u) b = A (t,u)+w (t,X (t,u))
      rw [one_smul,hInv]
    rw [hValue] at hd
    exact hd
  refine ⟨fun a => by simp only [Z,hY₀,hX₀],hRate,?_⟩
  intro t a
  have he : Real.exp (L*t) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left t.property.2 hL).trans (by simpa only [mul_comm] using hSmall))
  have hYb := hY.norm_jacobians_le_exp hY₀ hJac t.property a
  have hBoth := norm_flowJacobians_comp_le (hDY t a) (hDX t (Y (t,a)))
    (hY.jacobian_isUnit t a) (hX.jacobian_isUnit t (Y (t,a)))
  have hXb := hK t (Y (t,a))
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hXb.1
  refine ⟨hBoth.1.trans (mul_le_mul hXb.1 (hYb.1.trans he) (norm_nonneg _) hK₀),?_⟩
  rw [mul_comm K]
  exact hBoth.2.trans (mul_le_mul (hYb.2.trans he) hXb.2 (norm_nonneg _) (Real.exp_nonneg _))

end ChaplyginBlowup.Acoustic
