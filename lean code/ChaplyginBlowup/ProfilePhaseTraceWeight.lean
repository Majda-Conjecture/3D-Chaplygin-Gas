import ChaplyginBlowup.ProfilePhaseTraceL2
import ChaplyginBlowup.DerivativeWeight

/-! OpenAI's one-dimensional trace estimate loses a single angle derivative.
The manuscript's fixed-order shift absorbs that loss with a constant
independent of the fast phase and derivative order. -/

noncomputable section

open Set MeasureTheory ChaplyginBlowup.DerivativeWeight
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Angle

/-- The fixed absolute constant of the manuscript's derivative-shift estimate. -/
def phaseTraceShiftConstant : ℝ := Classical.choose lemma_3_4

theorem phaseTraceShiftConstant_pos : 0 < phaseTraceShiftConstant :=
  (Classical.choose_spec lemma_3_4).1

private theorem weight_le_succ (m : ℕ) {A R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) :
    weight m A R ≤ weight (m+1) A R := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hr : R^m ≤ R^(m+1) := pow_le_pow_right₀ hR (Nat.le_succ _)
  have hf : (m.factorial : ℝ) ≤ ((m+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have he : Real.exp (A*(m:ℝ)^16) ≤ Real.exp (A*((m+1:ℕ):ℝ)^16) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ m) 16) hA
  unfold weight
  exact mul_le_mul (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hf 2)
    (sq_nonneg _) (pow_nonneg hR₀ _)) he (Real.exp_nonneg _)
      (mul_nonneg (pow_nonneg hR₀ _) (sq_nonneg _))

set_option maxHeartbeats 9500000 in
theorem phaseGraph_weighted_l2_single_derivative_loss
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [∀ n, MeasurableSpace ((X × ℝ) [×n]→L[ℝ] E)]
    [∀ n, BorelSpace ((X × ℝ) [×n]→L[ℝ] E)]
    [∀ n, SecondCountableTopology ((X × ℝ) [×n]→L[ℝ] E)]
    (μ : Measure X) {p : ℝ} (hp : 0 < p) (spatialWeight angle : X → ℝ) (hω : Measurable spatialWeight)
    {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hP : ∀ x, Function.Periodic (fun s => F (x,s)) p)
    {A R H : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hNorm : ∀ n, eLpNorm (fun z => spatialWeight z.1 • iteratedFDeriv ℝ n F z) 2
      (μ.prod (volume.restrict (Ioc (0:ℝ) p))) ≤ ENNReal.ofReal (H*weight n A R))
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (m : ℕ) :
    eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ m F (x,angle x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (2/p+2*p) *
        (H*R*Real.exp (phaseTraceShiftConstant*(1+A)*(2:ℝ)^16*(θ⁻¹)^15)) *
        weight m (A+θ*(1+A)) R) := by
  let C := phaseTraceShiftConstant
  let B := H*R*Real.exp (C*(1+A)*(2:ℝ)^16*(θ⁻¹)^15) * weight m (A+θ*(1+A)) R
  have hB : 0 ≤ B := by
    dsimp only [B]
    unfold weight
    have := zero_le_one.trans hR
    positivity
  have hs : weight (m+1) A R ≤
      R*Real.exp (C*(1+A)*(2:ℝ)^16*(θ⁻¹)^15)*weight m (A+θ*(1+A)) R := by
    have h := ((Classical.choose_spec lemma_3_4).2 m 1 A 0 R θ hA le_rfl hR hθ₀ hθ₁).1
    norm_num only [zero_mul,Real.exp_zero,one_mul,add_zero,pow_one,Nat.cast_one,one_add_one_eq_two] at h
    simpa only [C,phaseTraceShiftConstant,show (2:ℝ)^16 = 65536 by norm_num] using h
  have hShifted : H*weight (m+1) A R ≤ B := by
    calc
      _ ≤ H*(R*Real.exp (C*(1+A)*(2:ℝ)^16*(θ⁻¹)^15)*weight m (A+θ*(1+A)) R) :=
        mul_le_mul_of_nonneg_left hs hH
      _ = B := by dsimp [B]; ring
  have hU := (hNorm m).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (weight_le_succ m hA hR) hH).trans hShifted))
  have hV := (hNorm (m+1)).trans (ENNReal.ofReal_le_ofReal hShifted)
  have h := phaseGraph_weighted_phaseJet_l2_le m μ hp spatialWeight angle hω hF hP hB hU hV
  simpa only [B,C,mul_assoc] using h

end ChaplyginBlowup.Angle
