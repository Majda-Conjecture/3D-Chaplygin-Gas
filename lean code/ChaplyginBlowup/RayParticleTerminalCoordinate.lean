import ChaplyginBlowup.RayFromParticleFlow

/-! The fixed terminal coordinate is the actual inverse-flow pullback
of the chosen transverse physical endpoint. -/

noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem particleFlow_terminal_coordinate (Q : E →ₗᵢ[ℝ] Space)
    {X : SpaceTime → Space} {z : SpaceTime} {m₀ Y : Space}
    (hOnto : ∀ w : Space, ⟪m₀,w⟫ = 0 → ∃ x : E, Q x = w)
    (hF : IsUnit (velocityJacobian X z))
    (hY : ⟪transportedPhaseCovector X m₀ z,Y⟫ = 0) :
    let ξ := Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X z Y)
    velocityJacobian X z (Q ξ) = Y ∧ ‖ξ‖ ≤ ‖inverseFlowJacobian X z‖*‖Y‖ := by
  have hPlane : ⟪m₀,inverseFlowJacobian X z Y⟫ = 0 := by
    simpa only [transportedPhaseCovector,adjoint_inner_left] using hY
  obtain ⟨x,hx⟩ := hOnto _ hPlane
  have hCoord : Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X z Y) = x :=
    (congrArg Q.toContinuousLinearMap.adjoint hx).symm.trans
      (congrArg (fun L : E →L[ℝ] E => L x) Q.adjoint_comp_self)
  refine ⟨?_,((congrArg norm hCoord).trans
    ((Q.norm_map x).symm.trans (congrArg norm hx))).le.trans
      ((inverseFlowJacobian X z).le_opNorm Y)⟩
  rw [hCoord,hx]
  exact congrArg (fun L : Space →L[ℝ] Space => L Y) (Ring.mul_inverse_cancel _ hF)

/-- The coordinate exponent is chosen before the current endpoint, flow,
height and finite history budget. -/
theorem exists_particleFlow_terminal_coordinate_power (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ d : ℕ, ∀ (Q : E →ₗᵢ[ℝ] Space)
      {X : SpaceTime → Space} {z : SpaceTime} {m₀ Y : Space},
      (∀ w : Space, ⟪m₀,w⟫ = 0 → ∃ x : E, Q x = w) →
      IsUnit (velocityJacobian X z) → ⟪transportedPhaseCovector X m₀ z,Y⟫ = 0 →
      ∀ {Kh h : ℝ}, 2 ≤ Kh → 1 ≤ h →
        ‖inverseFlowJacobian X z‖ ≤ Kh^k → ‖Y‖ ≤ A/h →
        ‖Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X z Y)‖ ≤ Kh^d := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ) < 2)
  refine ⟨k+c,fun Q X z m₀ Y hOnto hF hY Kh h hKh hh hInv hEnd => ?_⟩
  have hSize : ‖Y‖ ≤ Kh^c := (hEnd.trans (div_le_self hA hh)).trans
    (hc.le.trans (pow_le_pow_left₀ zero_le_two hKh c))
  exact (particleFlow_terminal_coordinate Q hOnto hF hY).2.trans
    ((mul_le_mul hInv hSize (norm_nonneg Y) (pow_nonneg (zero_le_two.trans hKh) k)).trans_eq
      (pow_add Kh k c).symm)

end ChaplyginBlowup.Acoustic
