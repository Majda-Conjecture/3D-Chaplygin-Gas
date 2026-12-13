import ChaplyginBlowup.ClosedSlowRayLabelCoefficients
import ChaplyginBlowup.RayParticleActivation

/-! Read all three neighboring-label errors on the actual support ball
from the closed coefficient and activation amplitude estimates. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 13000000 in
theorem closed_ray_scaled_activation_label_inputs
    {μ T L P ε ℓ Emax : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (hL : 0 ≤ L) (last : L ≤ μ*T) (hP : 2 ≤ P) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hℓ : 0 ≤ ℓ) (hEmax : 0 ≤ Emax)
    (coeff : SlowRayLabelCoefficientBounds μ T P f Φ)
    (B E₀ : ℝ → Space →L[ℝ] Space) (p q : ℝ → Space) (h : ℝ → ℝ)
    (u : Space → ℝ → Space) :
    let X := slowParticleMap μ Φ
    let n := EulerPacketCrossProduct.cross (p L) (q L)
    let s₀ := ‖(velocityJacobian X (L,0)).adjoint n‖⁻¹
    let m₀ := particleFlowActivationCovector X (L,0) n
    let A := Metric.closedBall (0 : Space) ℓ
    let d := Emax+ℓ*P^36/ε
    let M (a : Space) (t : ℝ) := slowParticleVelocityGradient μ f Φ (t,a)
    IsUnit (velocityJacobian X (L,0)) → ‖n‖ = 1 →
    (∀ t ∈ Icc L (μ*T), M 0 t = B t+h t • rankOne ℝ (q t) (p t)+E₀ t) →
    (∀ t ∈ Icc L (μ*T), ‖E₀ t‖ ≤ Emax) →
    (∀ a, ‖u a L-u 0 L‖ ≤ P^34*‖a‖) →
    0 ≤ d ∧ 0 < s₀ ∧ s₀⁻¹ ≤ P ∧
      (∀ a : A, 3*‖transportedPhaseCovector X m₀ (L,a)-s₀ • n‖/(s₀*ε) ≤ d) ∧
      (∀ a : A, 2*‖u a L-u 0 L‖/ε ≤ d) ∧
      ∃ E : A → ℝ → Space →L[ℝ] Space,
        (∀ (a : A) t, t ∈ Icc L (μ*T) → M a t = B t+h t • rankOne ℝ (q t) (p t)+E a t) ∧
        ∀ a t, t ∈ Icc L (μ*T) → ‖E a t‖ ≤ d := by
  intro X n s₀ m₀ A d M unit hn split ecap udiff
  have hPt : 1 ≤ P := one_le_two.trans hP
  have pp : 0 ≤ P := zero_le_one.trans hPt
  have hA (a : A) : ‖(a:Space)‖ ≤ ℓ := by
    rw [← dist_zero_right (a:Space)]
    exact a.property
  have np : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have sPos : 0 < s₀ := by
    apply inv_pos.mpr
    apply norm_pos_iff.mpr
    intro zero
    have oneNormal := particleFlowActivationCovector_norm unit np
    change ‖m₀‖ = 1 at oneNormal
    simp only [m₀,particleFlowActivationCovector,zero,smul_zero,norm_zero,zero_ne_one] at oneNormal
  have sInv : s₀⁻¹ ≤ P := by
    dsimp only [s₀]
    rw [inv_inv]
    exact ((velocityJacobian X (L,0)).adjoint.le_opNorm n).trans (by
      simpa only [adjoint.norm_map,hn,mul_one] using ((coeff L ⟨hL,last⟩).1 0).1)
  have dPos : 0 ≤ d := by dsimp only [d]; positivity
  have pPower : P ≤ P^36 := by
    simpa only [pow_one] using pow_le_pow_right₀ hPt (by decide : 1 ≤ 36)
  have three : 3*P^2 ≤ P^36 := calc
    _ ≤ P^2*P^2 := mul_le_mul_of_nonneg_right
      ((by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) (sq_nonneg P)
    _ = P^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ hPt (by decide)
  have two : 2*P^34 ≤ P^36 := calc
    _ ≤ P^2*P^34 := mul_le_mul_of_nonneg_right
      ((by norm_num : (2:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) (pow_nonneg pp _)
    _ = _ := by rw [← pow_add]
  have pay {x : ℝ} (hx : x ≤ P^36) : x*ℓ/ε ≤ ℓ*P^36/ε := by
    rw [mul_comm ℓ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx hℓ) hε.le
  have delta : ℓ*P^36/ε ≤ d := le_add_of_nonneg_left hEmax
  refine ⟨dPos,sPos,sInv,?_,?_,?_⟩
  · intro a
    have dd := (particleFlowActivation_ray_difference_le (z := (L,(a:Space))) unit np).trans
      (by simpa only [sub_zero] using ((coeff L ⟨hL,last⟩).2 0 a).2.1)
    calc
      _ ≤ 3*(P*‖(a:Space)‖)/(s₀*ε) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left dd (by norm_num)) (mul_nonneg sPos.le hε.le)
      _ = (3*s₀⁻¹*P)*‖(a:Space)‖/ε := by field_simp
      _ ≤ (3*P^2)*ℓ/ε := by
        apply div_le_div_of_nonneg_right _ hε.le
        have le := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left sInv (by norm_num : (0:ℝ) ≤ 3)) pp
        rw [pow_two,← mul_assoc]
        exact mul_le_mul le (hA a) (norm_nonneg _) (by positivity)
      _ ≤ d := (pay three).trans delta
  · intro a
    calc
      _ ≤ (2*P^34)*ℓ/ε := by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((udiff a).trans (mul_le_mul_of_nonneg_left (hA a) (pow_nonneg pp _))) zero_le_two) hε.le
      _ ≤ d := (pay two).trans delta
  let E (a : A) (t : ℝ) := E₀ t+(M a t-M 0 t)
  refine ⟨E,?_,?_⟩
  · intro a t ht
    dsimp only [E]
    rw [split t ht]
    abel
  · intro a t ht
    have td : t ∈ Icc 0 (μ*T) := ⟨hL.trans ht.1,ht.2⟩
    have md : ‖M a t-M 0 t‖ ≤ P*‖(a:Space)‖ := by
      simpa only [sub_zero] using ((coeff t td).2 0 a).2.2.1
    have lo : P*ℓ ≤ P*ℓ/ε :=
      (le_div_iff₀ hε).mpr (mul_le_of_le_one_right (mul_nonneg pp hℓ) hε₁)
    exact (norm_add_le _ _).trans (add_le_add (ecap t ht)
      ((md.trans (mul_le_mul_of_nonneg_left (hA a) pp)).trans (lo.trans (pay pPower))))

end ChaplyginBlowup.Seed
