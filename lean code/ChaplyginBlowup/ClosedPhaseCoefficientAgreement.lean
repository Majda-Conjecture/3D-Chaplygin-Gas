import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement
import ChaplyginBlowup.ProfileTotalJetProduct

/-! An ambient representative of the same physical parent preserves the
phase and the coefficient arrays on its original closed window. -/

noncomputable section

open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup

namespace Ray

/-- The closed total jets depend only on the values on that closed slab. -/
theorem ProfileTotalJetBound.congr_closed
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A r : ℝ} {N shift : ℕ} {H : ℕ → ℝ} {f g : ℝ × D → E}
    (h : ProfileTotalJetBound T f N shift A r H)
    (same : EqOn g f (Icc 0 T ×ˢ (univ : Set D))) :
    ProfileTotalJetBound T g N shift A r H := by
  intro t j hj x m
  have hs : profileSlabTimeSlice T g j t = profileSlabTimeSlice T f j t := by
    funext y
    exact iteratedDerivWithin_congr (fun s hs => same ⟨hs,mem_univ y⟩) t.property
  rw [hs]
  exact h t j hj x m

end Ray

namespace Acoustic

/-- Extend the same inverse map and velocity to the open collar used by
the mean inverse, retaining the physical phase and both scalar coefficients. -/
theorem physicalPhase_coefficients_eqOn_of_closed_representatives
    {T : ℝ} {Y Y' v v' : SpaceTime → Space} (m₀ : Space)
    (hY : EqOn Y' Y (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : EqOn v' v (Icc 0 T ×ˢ (univ : Set Space))) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let phase (Z : SpaceTime → Space) (z : SpaceTime) := ⟪m₀,Z z⟫_ℝ
    let b (Z : SpaceTime → Space) (z : SpaceTime) := (velocityJacobian Z z).adjoint m₀
    let ψ (Z V : SpaceTime → Space) (z : SpaceTime) := -⟪b Z z,V z⟫_ℝ
    let inv (Z : SpaceTime → Space) (z : SpaceTime) := (⟪b Z z,b Z z⟫_ℝ)⁻¹
    EqOn (phase Y') (phase Y) S ∧ EqOn (b Y') (b Y) S ∧
      EqOn (ψ Y' v') (ψ Y v) S ∧ EqOn (inv Y') (inv Y) S := by
  intro S phase b ψ inv
  have hJ : EqOn (velocityJacobian Y') (velocityJacobian Y) S := fun z hz =>
    congrArg (fun f : Space → Space => fderiv ℝ f z.2) (eq_spatial_slice_of_eqOn hY hz.1)
  have hn : EqOn (b Y') (b Y) S := by
    intro z hz
    dsimp only [b]
    rw [hJ hz]
  refine ⟨?_,hn,?_,?_⟩
  · intro z hz
    simp only [phase,hY hz]
  · intro z hz
    simp only [ψ,hn hz,hv hz]
  · intro z hz
    simp only [inv,hn hz]

end Acoustic

end ChaplyginBlowup
