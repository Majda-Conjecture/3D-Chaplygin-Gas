import ChaplyginBlowup.FirstChildActivationCompression
import ChaplyginBlowup.SecondPacketActivationScales
import ChaplyginBlowup.PhysicalGradientFrobenius

/-! At the actual activation the previous center matrix has enough
negative compression to absorb every error of operator norm at most one. -/

noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

/-- A positive activation retains at least the seed's local time floor. -/
abbrev PacketActivationTime (z : ℝ) := {t : ℝ // outerSlowWidth z 0 ≤ t}

def FirstChildCenterActivationBudget {μ z : ℝ} (child : ExactOuterLayer μ z 1) (ζ : ℝ)
    (activationTime : PacketActivationTime z := ⟨outerSlowWidth z 0,le_rfl⟩) : Prop :=
  μ*child.target = (activationTime:ℝ) ∧ 1 ≤ outerShearSize z 0 ∧
    outerShearSize z 0 ≤ outerShearSize z 1 ∧ (μ*child.target)⁻¹ ≤ outerShearSize z 1 ∧
    ∀ E : Space →L[ℝ] Space, ‖E‖ ≤ 1 →
      ⟪(child.parentGradient+E) child.normal,child.normal⟫_ℝ ≤ -1 ∧
        ‖child.parentGradient+E‖ ≤ ζ*outerShearSize z 1 ∧
        spatialMatrixFrobeniusNorm (child.parentGradient+E) ≤ ζ*outerShearSize z 1

theorem IsFirstPacketExactOuterChild.activation_remainder
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq ζ : ℝ}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter
      ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    (target : ray.data.targetTime = outerSlowWidth z 0) (scales : FirstChildActivationScales z ζ) :
    FirstChildCenterActivationBudget child ζ := by
  obtain ⟨_hz,one,order,history,twice,paid⟩ := scales
  have clock : μ*child.target = outerSlowWidth z 0 := by rw [cert.1,target]; field_simp [hμ.ne']
  have pressure := cert.activation_compression
  rw [clock] at pressure
  have diagonal : ⟪child.parentGradient child.normal,child.normal⟫_ℝ ≤ -2 :=
    (real_inner_comm _ _).le.trans (pressure.trans (neg_le_neg twice))
  refine ⟨clock,one,order,by rwa [clock],?_⟩
  intro E hE
  have hErr : ⟪E child.normal,child.normal⟫_ℝ ≤ 1 := calc
    _ ≤ ‖E child.normal‖*‖child.normal‖ := real_inner_le_norm _ _
    _ ≤ (‖E‖*‖child.normal‖)*‖child.normal‖ := mul_le_mul_of_nonneg_right (E.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := by simpa only [child.normalUnit,mul_one] using hE
  have cap : ‖child.parentGradient+E‖ ≤ 96*outerShearSize z 0+1 :=
    (norm_add_le _ _).trans (add_le_add cert.2.2.2.1 hE)
  have nonnegative := (norm_nonneg _).trans cap
  refine ⟨?_,by linarith only [cap,paid,nonnegative],
    (spatialMatrixFrobeniusNorm_le_two_opNorm _).trans ((mul_le_mul_of_nonneg_left cap zero_le_two).trans paid)⟩
  rw [add_apply,inner_add_left]
  linarith only [diagonal,hErr]

end ChaplyginBlowup.Seed
