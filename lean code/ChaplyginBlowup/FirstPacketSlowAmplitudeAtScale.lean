import ChaplyginBlowup.FirstPacketSlowAmplitudeCost
import ChaplyginBlowup.FirstPacketLowAmplitudeAtScale
import ChaplyginBlowup.OuterSeedActualFirstPacketCylinderClass

/-! Pay the slow amplitude bound using the actual first ray and its
selected cylinder class. The exponent precedes the Mach and profile choices. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The actual ray normalization and the order-two cylinder witness
give a common slow derivative exponent for every truncation. -/
theorem exists_first_packet_slow_amplitude_exponent
    {Rm L C : ℝ} (hRm : 0 ≤ Rm) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {μ S ℓ K X z Rw propagationBudget : ℝ}
      {v : SpaceTime → Space} {c : SpaceTime → ℝ},
      ∀ (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (_hμ : 0 ≤ μ),
      μ ≤ 1 → 0 < ℓ → ℓ ≤ 1 → 1 ≤ z → z^4 = X → ray.data.hchild = Real.exp z →
      let G := 1+(1+Rm)*Real.log (X^L)
      FirstOuterRayPacketCylinderWordClass ray c Rw propagationBudget (C*(G+8*z)) →
      ∀ {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c N a V →
      ∀ w ∈ Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space),
        ‖fderivWithin ℝ a (Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)) w‖ ≤ Real.exp (E*z) := by
  obtain ⟨Cslow,hCslow,slow⟩ := exists_first_packet_slow_amplitude_cost
  let D := 8+Real.log 16+C*(9+4*(1+Rm)*L)
  have hD : 1 ≤ D := by
    have positive : 0 ≤ C*(9+4*(1+Rm)*L) := by positivity
    dsimp only [D]
    linarith only [positive,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)]
  refine ⟨1+Cslow*D,le_add_of_nonneg_right (mul_nonneg hCslow.le (zero_le_one.trans hD)),?_⟩
  intro μ S ℓ K X z Rw propagationBudget v c ray hμ hμ₁ hℓ hℓ₁ hz hX hChild G cylinder N a V profiles w hw
  have hXpos : 0 < X := hX ▸ pow_pos (zero_lt_one.trans_le hz) 4
  have hLogX : Real.log X ≤ 4*z := by
    rw [← hX,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz)]
  have hG : G+8*z ≤ (9+4*(1+Rm)*L)*z := by
    dsimp only [G]
    rw [Real.log_rpow hXpos]
    nlinarith only [hz,mul_le_mul_of_nonneg_left hLogX
      (mul_nonneg (show 0 ≤ 1+Rm by linarith only [hRm]) hL)]
  have price : C*(G+8*z) ≤ D*z :=
    (mul_le_mul_of_nonneg_left hG hC).trans (by
      dsimp only [D]
      nlinarith only [hz,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16),
        mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)) (zero_le_one.trans hz)])
  have amplitude : 8*Real.exp 6*ℓ*ray.data.hchild/ray.data.s₀ ≤
      16*Real.exp 6*Real.exp z := by
    apply (div_le_iff₀ ray.data.ray_scale_pos).mpr
    rw [hChild]
    calc
      _ ≤ (8*Real.exp 6)*Real.exp z :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hℓ₁) (Real.exp_nonneg _)
      _ = (16*Real.exp 6*Real.exp z)*((1:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ray.initial_scale_lower (by positivity)
  have hDlarge : 7+Real.log 16 ≤ D := by
    have positive : 0 ≤ C*(9+4*(1+Rm)*L) := by positivity
    dsimp only [D]
    linarith only [positive]
  have paid : μ*(8*Real.exp 6*ℓ*ray.data.hchild/ray.data.s₀) ≤ Real.exp (D*z) := calc
    _ ≤ 8*Real.exp 6*ℓ*ray.data.hchild/ray.data.s₀ :=
      mul_le_of_le_one_left (by positivity [ray.data.child_nonneg,ray.data.ray_scale_pos]) hμ₁
    _ ≤ 16*Real.exp 6*Real.exp z := amplitude
    _ = Real.exp (Real.log 16+6+z) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 16)]
    _ ≤ Real.exp ((7+Real.log 16)*z) := Real.exp_le_exp.mpr (by
      nlinarith only [hz,le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)) hz])
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hDlarge (zero_le_one.trans hz))
  have cap := slow ray hμ hℓ hℓ₁ (one_le_mul_of_one_le_of_one_le hD hz) paid
    ((cylinder.2.2 hμ 2 (by decide)).mono_budget price) profiles w hw
  exact cap.trans (Real.exp_le_exp.mpr (by nlinarith only [zero_le_one.trans hz]))

end ChaplyginBlowup.Seed
