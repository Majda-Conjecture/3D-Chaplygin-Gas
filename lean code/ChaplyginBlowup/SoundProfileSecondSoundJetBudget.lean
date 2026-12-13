import ChaplyginBlowup.SoundProfileHessian

/-! Direct low spatial estimates of the literal second acoustic term.
The entire two-fast-derivative term is retained in the Hessian. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 14500000 in
theorem secondSoundProfile_spatialJetCosts {freq B B₁ B₂ P₁ P₂ G G₁ G₂ : ℝ} (hf : 1 ≤ freq)
    {b φ : Space → ℝ} {g : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (x : Space) :
    let U := scalarPhaseEval freq φ g
    let U₁ := scalarPhaseEval freq φ (deriv g)
    let U₂ := scalarPhaseEval freq φ (deriv (deriv g))
    let lead (y : Space) := (freq^2)⁻¹*(b y*U y)
    let R := secondSoundProfileHessianRemainder freq b φ g x
    let C := G₁*(2*B₁*P₁+B*P₂)+G*B₂
    |b x| ≤ B → ‖gradient b x‖ ≤ B₁ → ‖fderiv ℝ (gradient b) x‖ ≤ B₂ →
    ‖gradient φ x‖ ≤ P₁ → ‖fderiv ℝ (gradient φ) x‖ ≤ P₂ →
    |U x| ≤ G → |U₁ x| ≤ G₁ → |U₂ x| ≤ G₂ →
    |lead x| ≤ (B*G)*(freq^2)⁻¹ ∧
      ‖gradient lead x‖ ≤ (G*B₁+B*G₁*P₁)*freq⁻¹ ∧
      ‖R‖ ≤ C*(freq⁻¹+(freq^2)⁻¹) ∧
      ‖fderiv ℝ (gradient lead) x‖ ≤ B*G₂*P₁^2+2*C := by
  intro U U₁ U₂ lead R C hB hB₁ hB₂ hP₁ hP₂ hG hG₁ hG₂
  let δ₁ := freq⁻¹
  let δ₂ := (freq^2)⁻¹
  have hf₀ := zero_lt_one.trans_le hf
  have hδ₁ : 0 ≤ δ₁ := inv_nonneg.mpr hf₀.le
  have hδ₂ : 0 ≤ δ₂ := inv_nonneg.mpr (sq_nonneg _)
  have hδ₂₁ : δ₂ ≤ δ₁ := inv_anti₀ hf₀ (by simpa only [pow_one] using pow_le_pow_right₀ hf (by decide : 1 ≤ 2))
  have hδ₁U : δ₁ ≤ 1 := (inv_le_one₀ hf₀).mpr hf
  have hφ₁ := (norm_nonneg _).trans hP₁
  have hφ₂ := (norm_nonneg _).trans hP₂
  have hb₀ := (abs_nonneg _).trans hB
  have hb₁ := (norm_nonneg _).trans hB₁
  have hb₂ := (norm_nonneg _).trans hB₂
  have hG₀ := (abs_nonneg _).trans hG
  have hG₁₀ := (abs_nonneg _).trans hG₁
  have hG₂₀ := (abs_nonneg _).trans hG₂
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hValue : |lead x| ≤ (B*G)*δ₂ := by
    change |δ₂*(b x*U x)| ≤ _
    rw [abs_mul,abs_of_nonneg hδ₂,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hB hG (abs_nonneg _) hb₀) hδ₂).trans_eq (mul_comm _ _)
  have hU : ContDiff ℝ ∞ U := hg.comp (contDiff_const.mul hφ)
  have hDerived : fderiv ℝ U x = (freq*U₁ x) • fderiv ℝ φ x := by
    apply ContinuousLinearMap.ext
    intro v
    change directional v U x = _
    rw [smul_apply,smul_eq_mul]
    exact (congrFun (phaseEval_directional freq hφ hg v) x).trans (by dsimp only [U₁,directional]; ring)
  have hGradEq (u : Space → ℝ) : ‖gradient u x‖ = ‖fderiv ℝ u x‖ :=
    (toDual ℝ Space).symm.norm_map _
  have hGrad : ‖gradient lead x‖ ≤ (G*B₁+B*G₁*P₁)*δ₁ := by
    rw [hGradEq]
    change ‖fderiv ℝ (δ₂ • (fun y => b y*U y)) x‖ ≤ _
    rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_fun_mul (hb.differentiable (by simp) x) (hU.differentiable (by simp) x),
      hDerived,smul_add,smul_smul,smul_smul,smul_smul]
    have he : (δ₂*b x)*(freq*U₁ x) = δ₁*(b x*U₁ x) := by
      dsimp only [δ₂,δ₁]
      field_simp [hf₀.ne'] <;> ring
    have hCost₁ : |δ₂*U x| * ‖fderiv ℝ b x‖ ≤ (G*B₁)*δ₁ := by
      rw [abs_mul,abs_of_nonneg hδ₂,← hGradEq]
      have hB' := mul_le_mul hG hB₁ (norm_nonneg _) hG₀
      calc
        _ = δ₂*(|U x| * ‖gradient b x‖) := by ring
        _ ≤ δ₂*(G*B₁) := mul_le_mul_of_nonneg_left hB' hδ₂
        _ ≤ _ := (mul_le_mul_of_nonneg_right hδ₂₁ (mul_nonneg hG₀ hb₁)).trans_eq (mul_comm _ _)
    have hCost₂ : |δ₁*(b x*U₁ x)| * ‖fderiv ℝ φ x‖ ≤ (B*G₁*P₁)*δ₁ := by
      rw [abs_mul,abs_of_nonneg hδ₁,abs_mul,← hGradEq]
      calc
        _ = δ₁*((|b x| * |U₁ x|)*‖gradient φ x‖) := by ring
        _ ≤ δ₁*((B*G₁)*P₁) := mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hB hG₁ (abs_nonneg _) hb₀) hP₁ (norm_nonneg _) (mul_nonneg hb₀ hG₁₀)) hδ₁
        _ = _ := mul_comm _ _
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,he]
    exact (add_le_add hCost₂ hCost₁).trans_eq (by ring)
  have hR : ‖R‖ ≤ C*(δ₁+δ₂) := by
    refine (norm_secondSoundProfileHessianRemainder_le hf₀ b φ g x).trans ?_
    change (|U₁ x| / freq)*(2*‖gradient b x‖*‖gradient φ x‖+|b x| * ‖fderiv ℝ (gradient φ) x‖)+
      (|U x| / freq^2)*‖fderiv ℝ (gradient b) x‖ ≤ _
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have hMix := add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hB₁ zero_le_two) hP₁ (norm_nonneg _)
      (mul_nonneg zero_le_two hb₁)) (mul_le_mul hB hP₂ (norm_nonneg _) hb₀)
    have hPay₁ := mul_le_mul (mul_le_mul_of_nonneg_right hG₁ hδ₁) hMix (by positivity) (mul_nonneg hG₁₀ hδ₁)
    have hPay₂ := mul_le_mul (mul_le_mul_of_nonneg_right hG hδ₂) hB₂ (norm_nonneg _) (mul_nonneg hG₀ hδ₂)
    apply (add_le_add hPay₁ hPay₂).trans
    have hx := mul_nonneg (mul_nonneg hG₀ hb₂) hδ₁
    have hy : 0 ≤ G₁*(2*B₁*P₁+B*P₂)*δ₂ := by positivity
    dsimp only [C]
    nlinarith only [hx,hy]
  have hHess : ‖fderiv ℝ (gradient lead) x‖ ≤ B*G₂*P₁^2+2*C := by
    rw [second_sound_profile_hessian_operator hf₀.ne' hb hφ hg x]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_mul,norm_rankOne,← pow_two]
    have hLeadBound := mul_le_mul (mul_le_mul hB hG₂ (abs_nonneg _) hb₀)
      (pow_le_pow_left₀ (norm_nonneg _) hP₁ 2) (sq_nonneg _) (mul_nonneg hb₀ hG₂₀)
    have hR' := hR.trans (mul_le_mul_of_nonneg_left (add_le_add hδ₁U (hδ₂₁.trans hδ₁U)) hC)
    refine (add_le_add hLeadBound hR').trans_eq ?_
    ring
  exact ⟨hValue,hGrad,hR,hHess⟩

end ChaplyginBlowup.Acoustic
