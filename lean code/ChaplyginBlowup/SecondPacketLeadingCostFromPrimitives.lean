import ChaplyginBlowup.SecondPacketLeadingPrimitiveBounds
import ChaplyginBlowup.LeadingCutoffPhysicalCost

/-! Pay the leading-wave Carleman norms from the primitive physical
history, propagation and spatial geometry bounds. -/

noncomputable section
namespace ChaplyginBlowup.Seed
open Ray

set_option maxHeartbeats 7000000 in
/-- A single cap on the primitive constants pays the exact cost of the
closed weighted spatial leading norms. -/
theorem leadingCutoff_physical_cost_from_primitives
    {B μ T s C Kf L Qmax Amax J Bder r M a₀ volumeCost distortion A D CQ rY rQ : ℝ}
    (hB : 2 ≤ B) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T ≤ B)
    (hC : C*s^2 ≤ 1) (hK : Kf ∈ Set.Ioc 0 B) (hL : L ∈ Set.Icc 0 B)
    (hQ : Qmax ∈ Set.Icc 0 B) (hAmax : Amax ∈ Set.Icc 0 B)
    (hJ : J ∈ Set.Icc 0 B) (hBder : Bder ∈ Set.Icc 0 B) (hr : r ∈ Set.Icc 0 B)
    (hM : M ∈ Set.Icc 0 B) (ha₀ : a₀ ∈ Set.Icc 0 B)
    (hVolume : volumeCost ∈ Set.Icc 0 B) (hDistortion : distortion ∈ Set.Icc 0 B)
    (hExp : Real.exp A ≤ B)
    (hD : D ∈ Set.Icc 0 B) (hCQ : CQ ∈ Set.Icc 0 B)
    (hrY : rY ∈ Set.Icc 0 B) (hrQ : rQ ∈ Set.Icc 0 B) :
    let H₀ := (3*M^2*a₀)*(Real.sqrt volumeCost+1)
    let κ := (1-C*(s/Real.pi)^2)/(Kf^2*(1+s/Real.pi*L)^2)
    let K := 2*Real.sqrt s*(1+Amax*((s/Real.pi)*Qmax^2/κ))
    let D₀ := 1+K*(Real.sqrt s*Amax)
    let K₀ := (1+J)*max (max 1 D₀) (2*(K*Real.sqrt s+(T-s)))
    let rU := 2*r*(1+K₀*Bder)
    let HU := 2*K₀*H₀
    let Rphys := 2*(rY*((D+1)*(4*max rQ rU)+2)*Real.exp A)
    let Hphys := (Real.sqrt distortion+1)*(3*CQ*(μ*HU))
    Hphys ≤ B^200 ∧ Rphys ≤ B^250 := by
  intro H₀ κ K D₀ K₀ rU HU Rphys Hphys
  let P := B^10
  have hB₁ : 1 ≤ B := one_le_two.trans hB
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have Bpow (n : ℕ) (hn : 1 ≤ n) : B ≤ B^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hB₁ hn
  have hBP : B ≤ P := Bpow 10 (by decide)
  have hP : 2 ≤ P := hB.trans hBP
  have up {x : ℝ} (hx : x ∈ Set.Icc 0 B) : x ∈ Set.Icc 0 P := ⟨hx.1,hx.2.trans hBP⟩
  obtain ⟨_,hκ,hκBound⟩ := signed_history_coercivity_inverse_le hs hC hK.1 hL.1
  have sL : s*L ≤ B^2 := by
    rw [pow_two]
    exact mul_le_mul (hsT.trans hT) hL.2 hL.1 hB₀
  have tL : 1+s*L ≤ B^3 := calc
    _ ≤ B^2+B^2 := add_le_add (one_le_pow₀ hB₁) sL
    _ = 2*B^2 := (two_mul _).symm
    _ ≤ B*B^2 := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = B^3 := by ring
  have invBound : κ⁻¹ ≤ P := by
    apply hκBound.trans
    calc
      _ ≤ B*B^2*(B^3)^2 := mul_le_mul
        (mul_le_mul hB (pow_le_pow_left₀ hK.1.le hK.2 2) (sq_nonneg _) hB₀)
        (pow_le_pow_left₀ (by positivity [hs,hL.1]) tL 2) (sq_nonneg _) (by positivity)
      _ = B^9 := by ring
      _ ≤ P := pow_le_pow_right₀ hB₁ (by decide)
  have hVol : Real.sqrt volumeCost ≤ B :=
    (Real.sqrt_le_left hB₀).2 (hVolume.2.trans (Bpow 2 (by decide)))
  have hVol₁ : Real.sqrt volumeCost+1 ≤ B^2 := by
    calc
      _ ≤ B+B := add_le_add hVol hB₁
      _ = 2*B := (two_mul _).symm
      _ ≤ B*B := mul_le_mul_of_nonneg_right hB hB₀
      _ = B^2 := by ring
  have H₀₀ : 0 ≤ H₀ := by unfold H₀; positivity [ha₀.1]
  have hH₀ : H₀ ≤ P := by
    have h3 : (3:ℝ) ≤ B^2 := (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hB 2)
    calc
      _ ≤ (B^2*B^2*B)*B^2 := mul_le_mul
        (mul_le_mul (mul_le_mul h3 (pow_le_pow_left₀ hM.1 hM.2 2) (sq_nonneg _) (sq_nonneg _))
          ha₀.2 ha₀.1 (by positivity)) hVol₁ (by positivity) (by positivity)
      _ = B^7 := by ring
      _ ≤ P := pow_le_pow_right₀ hB₁ (by decide)
  have hHist := leadingCutoff_carleman_cost_le_power hP hs hsT (hT.trans hBP) hκ invBound
    (up hQ).1 (up hQ).2 (up hAmax).1 (up hAmax).2 (up hJ).1 (up hJ).2
    (up hBder).1 (up hBder).2 H₀₀ hH₀ (up hr).1 (up hr).2
  have hHU₀ : 0 ≤ HU := mul_nonneg (mul_nonneg zero_le_two hHist.1) H₀₀
  have hrU₀ : 0 ≤ rU := by unfold rU; positivity [hr.1,hHist.1,hBder.1]
  have hPhys := leadingCutoff_physical_cost_le_power hP (hExp.trans hBP) hμ hμ₁
    (up hDistortion).1 (up hDistortion).2 (up hCQ).1 (up hCQ).2 hHU₀ hHist.2.2.1
    (up hD).1 (up hD).2 (up hrY).1 (up hrY).2 (up hrQ).1 (up hrQ).2 hrU₀ hHist.2.2.2
  exact ⟨hPhys.2.1.trans_eq (by unfold P; rw [← pow_mul]),hPhys.2.2.2.trans_eq (by unfold P; rw [← pow_mul])⟩

/-- Pass from the two proved cost powers to the logarithmic cost used
in the finite-profile parameter choice. -/
theorem leadingCutoff_log_of_power_caps {U H r a : ℝ}
    (hU : 2 ≤ U) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hHcap : H ≤ U^200) (hrcap : r ≤ U^250) (ha : Real.exp a ≤ U) :
    Real.log (1+H)+Real.log r+a ≤ 452*Real.log U := by
  have hU₁ : 1 ≤ U := one_le_two.trans hU
  have hU₀ : 0 < U := zero_lt_one.trans_le hU₁
  have hHup : 1+H ≤ U^201 := calc
    _ ≤ U^200+U^200 := add_le_add (one_le_pow₀ hU₁) hHcap
    _ = 2*U^200 := (two_mul _).symm
    _ ≤ U*U^200 := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = _ := (pow_succ' _ _).symm
  have h₀ := Real.log_le_log (by positivity : 0 < 1+H) hHup
  have h₁ := Real.log_le_log (zero_lt_one.trans_le hr) hrcap
  have h₂ := (Real.le_log_iff_exp_le hU₀).2 ha
  rw [Real.log_pow] at h₀ h₁
  norm_num only [Nat.cast_ofNat] at h₀ h₁
  linarith only [h₀,h₁,h₂]

end ChaplyginBlowup.Seed
