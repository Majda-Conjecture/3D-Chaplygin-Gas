import ChaplyginBlowup.JacobiOrdinaryKinematics
import ChaplyginBlowup.JacobiPhysicalDifference
import ChaplyginBlowup.L2OperatorFieldLimits
import Mathlib.Topology.Instances.RealVectorSpace

/-! The physical ordinary-source response is linear once the normalised
displacement and rate are unique. The bound uses the same weighted norm. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem PhysicalJacobiKinematics.velocity_unique {T : ℝ} {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} {η dη : TimeL2 T SpatialL2} {u w : MassSlabL2 T ρ}
    (U : PhysicalJacobiKinematics X v ρ η dη u)
    (W : PhysicalJacobiKinematics X v ρ η dη w)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a)) : u = w := by
  have hξ : U.ξ = W.ξ := L.injective
    ((normalisedJacobi_eq_of_pullback L hL U.ξ_pullback).trans
      (normalisedJacobi_eq_of_pullback L hL W.ξ_pullback).symm)
  have hD : U.Dξ = W.Dξ := L.injective
    ((normalisedJacobi_eq_of_pullback L hL U.Dξ_pullback).trans
      (normalisedJacobi_eq_of_pullback L hL W.Dξ_pullback).symm)
  apply Lp.ext
  filter_upwards [U.velocity_ae,W.velocity_ae] with z hu hw
  rw [hu,hw,hξ,hD]

theorem PhysicalJacobiKinematics.velocity_norm_le {T : ℝ} {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} {η dη : TimeL2 T SpatialL2} {u : MassSlabL2 T ρ}
    (U : PhysicalJacobiKinematics X v ρ η dη u)
    (hM : MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ))
    {C : ℝ} (hC : 0 ≤ C)
    (hBd : ∀ᵐ z ∂slabMassMeasure T ρ, ‖velocityJacobian v z‖ ≤ C) :
    ‖u‖ ≤ ‖dη‖+C*‖η‖ := by
  let A := boundedL2Multiplier hM
  have he : u = U.Dξ - A U.ξ := by
    apply Lp.ext
    filter_upwards [U.velocity_ae,boundedL2Multiplier_ae hM U.ξ,
      Lp.coeFn_sub U.Dξ (A U.ξ)] with z hu hA hD
    change (U.Dξ - A U.ξ) z = U.Dξ z - A U.ξ z at hD
    rw [hu,hD,hA]
  rw [he,← U.ξ_norm,← U.Dξ_norm]
  exact (norm_sub_le _ _).trans
    (add_le_add le_rfl (A.le_of_opNorm_le (boundedL2Multiplier_norm_le hM hC hBd) _))

theorem exists_jacobiVelocity_linear_response {T : ℝ} {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} {a κ C : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hM : MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ))
    (hBd : ∀ᵐ z ∂slabMassMeasure T ρ, ‖velocityJacobian v z‖ ≤ C)
    (J : MassSlabL2 T ρ → MassSlabL2 T ρ)
    (hSub : ∀ G H, J (G-H) = J G-J H)
    (hJ : ∀ G, ∃ η dη : TimeL2 T SpatialL2,
      Nonempty (PhysicalJacobiKinematics X v ρ η dη (J G)) ∧
      ‖dη‖ ≤ (a/κ)*‖G‖ ∧ ‖η‖ ≤ a*‖dη‖) :
    ∃ L : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ,
      (∀ G, L G = J G) ∧ ‖L‖ ≤ (1+C*a)*(a/κ) := by
  let M := (1+C*a)*(a/κ)
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hBound (G : MassSlabL2 T ρ) : ‖J G‖ ≤ M*‖G‖ := by
    obtain ⟨η,dη,⟨K⟩,hdη,hη⟩ := hJ G
    calc
      _ ≤ ‖dη‖+C*‖η‖ := K.velocity_norm_le hM hC hBd
      _ ≤ ‖dη‖+C*(a*‖dη‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hη hC)
      _ = (1+C*a)*‖dη‖ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hdη (by positivity)).trans_eq (mul_assoc _ _ _).symm
  let A := AddMonoidHom.ofMapSub J hSub
  let L := A.toRealLinearMap (AddMonoidHomClass.continuous_of_bound A M hBound)
  exact ⟨L,fun _ => rfl,opNorm_le_bound _ hM₀ hBound⟩

end ChaplyginBlowup.Acoustic
