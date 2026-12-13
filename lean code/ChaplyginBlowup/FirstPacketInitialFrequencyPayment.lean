import ChaplyginBlowup.FirstRayInitialAmplitudePayment
import ChaplyginBlowup.OuterUniformTailBudget

/-! At zero activation the actual initial ray pays the oscillatory
and mean contributions to the old-window Sobolev estimate. -/

noncomputable section

open Set EulerPacketMovingFrame

namespace ChaplyginBlowup.Acoustic

/-- On the seed's old window the physical first-ray amplitude pays the
phase loss at the actual scheduled order. The mean has only the finite
coefficient cost, which takes a quarter power of the same frequency. -/
theorem first_packet_history_phase_and_mean_at_scheduled_order
    {z α cost : ℝ} (hz : 16 ≤ z) (q : ℕ)
    (order : (q:ℝ) ≤ Real.sqrt (Real.sqrt z))
    (amplitude : α ≤ Real.exp ((9+Real.log 32)*z-z^4/4)) :
    let f := outerLayerFrequency z 0
    cost ≤ (Real.log f)/4 →
    16 ≤ f ∧ Real.exp cost*α*f^q ≤ f^(-2:ℝ) ∧
      Real.exp cost*(f^2)⁻¹ ≤ f^(-7/4:ℝ) := by
  intro f hCost
  let ℓ := z^(3/2:ℝ)
  have hz₁ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 16).trans hz
  have hz₀ := zero_le_one.trans hz₁
  have hℓ₀ : 0 ≤ ℓ := Real.rpow_nonneg hz₀ _
  have hfpos : 0 < f := Real.exp_pos _
  have hf : f = Real.exp ℓ := rfl
  have hLog : Real.log f = ℓ := Real.log_exp _
  have hZℓ : z ≤ ℓ := calc
    z = z^(1:ℝ) := (Real.rpow_one z).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz₁ (by norm_num)
  have hℓZ : ℓ ≤ z^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz₁ (by norm_num)
  have hf16 : 16 ≤ f := calc
    _ ≤ ℓ := hz.trans hZℓ
    _ ≤ ℓ+1 := le_add_of_nonneg_right zero_le_one
    _ ≤ f := Real.add_one_le_exp ℓ
  have hq : (q:ℝ) ≤ z := order.trans <|
    (Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr hz₁))).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hz₁))
  have log32 : Real.log 32 ≤ 5 := by
    rw [show (32:ℝ) = 2^(5:ℕ) by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have early : (9+Real.log 32)*z ≤ z^3 := calc
    _ ≤ z*z := mul_le_mul_of_nonneg_right (by linarith only [log32,hz]) hz₀
    _ = z^2 := (pow_two z).symm
    _ ≤ _ := pow_le_pow_right₀ hz₁ (by decide : 2 ≤ 3)
  have phase : ((q:ℝ)+9/4)*ℓ ≤ 2*z^3 := calc
    _ ≤ (z+9/4)*z^2 :=
      mul_le_mul (add_le_add hq le_rfl) hℓZ hℓ₀ (by positivity)
    _ ≤ (2*z)*z^2 := mul_le_mul_of_nonneg_right (by linarith only [hz]) (sq_nonneg _)
    _ = _ := by ring
  have large : 3*z^3 ≤ z^4/4 := by
    have h := mul_le_mul_of_nonneg_right ((by norm_num : (12:ℝ) ≤ 16).trans hz)
      (pow_nonneg hz₀ 3)
    nlinarith only [h]
  rw [hLog] at hCost
  have bound : cost+((9+Real.log 32)*z-z^4/4)+(q:ℝ)*ℓ ≤ (-2:ℝ)*ℓ := by
    linarith only [hCost,early,phase,large]
  have expF (p : ℝ) : Real.exp (p*ℓ) = f^p := by
    rw [Real.rpow_def_of_pos hfpos,hLog,mul_comm p ℓ]
  have hCoeff : Real.exp cost ≤ f^(1/4:ℝ) := by
    rw [← expF]
    exact Real.exp_le_exp.mpr (hCost.trans_eq (by ring))
  refine ⟨hf16,?_,?_⟩
  · calc
      _ ≤ Real.exp cost*Real.exp ((9+Real.log 32)*z-z^4/4)*f^q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left amplitude (Real.exp_nonneg _)) (pow_nonneg hfpos.le _)
      _ = Real.exp (cost+((9+Real.log 32)*z-z^4/4)+(q:ℝ)*ℓ) := by
        rw [hf,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      _ ≤ Real.exp ((-2:ℝ)*ℓ) := Real.exp_le_exp.mpr bound
      _ = _ := expF _
  · calc
      _ ≤ f^(1/4:ℝ)*(f^2)⁻¹ := mul_le_mul_of_nonneg_right hCoeff (by positivity)
      _ = _ := by
        rw [← Real.rpow_ofNat f,← Real.rpow_neg hfpos.le,← Real.rpow_add hfpos]
        norm_num

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Ray

open Acoustic

theorem physicalGeometry_first_history_phase_and_mean
    {ι : Type*} {D : PhysicalGeometryData ι} {F F₁ Z Z₁ : ℝ → ℝ}
    (geo : PhysicalGeometryConclusion D F F₁ Z Z₁)
    {z cost : ℝ} {q : ℕ} (hz : 16 ≤ z)
    (hUnit : ‖D.r D.center D.t₀‖ = 1) (hRadius : D.δ ≤ 1)
    (hΘ : D.Θ ≤ 4*(z^4)^2) (hσ : D.σ = Real.sqrt (((z^4)^2)⁻¹))
    (hChild : D.hchild = outerShearSize z 1) (order : (q:ℝ) ≤ Real.sqrt (Real.sqrt z)) :
    let f := outerLayerFrequency z 0
    cost ≤ (Real.log f)/4 →
      16 ≤ f ∧ Real.exp cost*D.amplitude*f^q ≤ f^(-2:ℝ) ∧
        Real.exp cost*(f^2)⁻¹ ≤ f^(-7/4:ℝ) := by
  intro f paid
  have ht : D.t₀ ∈ D.S := by
    simpa only [PhysicalGeometryData.time,physicalTime,mul_zero,add_zero] using
      D.time_mem ⟨le_rfl,D.horizon_pos.le⟩
  have hZ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 16).trans hz
  have bound := physicalGeometry_first_initial_amplitude_le_exp geo hZ rfl hΘ hσ ht hUnit hRadius hChild
  exact first_packet_history_phase_and_mean_at_scheduled_order hz q order bound paid

end ChaplyginBlowup.Ray
