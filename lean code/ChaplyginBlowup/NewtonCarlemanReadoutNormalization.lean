import ChaplyginBlowup.NewtonCarlemanOrderNorm

/-! The physical source readout can use the Fourier normalization in
its ambient norm while keeping each original finite-order source norm. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℝ (H m)]

theorem carlemanOrderNorm_zero (radius freq : ℝ)
    (L : ∀ m, H m →L[ℝ] E) : carlemanOrderNorm radius freq L 0 = 0 := by
  have h (m : ℕ) : orderReadoutNorm L 0 m = 0 := by
    apply le_antisymm
    · unfold orderReadoutNorm
      simpa only [norm_zero,ENNReal.ofReal_zero] using
        iInf_le (fun y : {y : H m // L m y = 0} => ENNReal.ofReal ‖y.val‖)
          ⟨0,map_zero (L m)⟩
    · exact bot_le
  simp only [carlemanOrderNorm,funext h,carlemanNorm,ENNReal.zero_div,iSup_const]

theorem carlemanOrderNorm_antitone_radius {A A' freq : ℝ} (hf : 0 ≤ freq) (hA : A ≤ A')
    (L : ∀ m, H m →L[ℝ] E) (x : E) :
    carlemanOrderNorm A' freq L x ≤ carlemanOrderNorm A freq L x :=
  carlemanNorm_antitone_radius hf hA (orderReadoutNorm L x)

theorem carlemanOrderNorm_smul_restrict {k : ℝ} (hk : k ≠ 0) (A freq : ℝ)
    (L : ∀ m, H m →L[ℝ] E) (x : E) :
    carlemanOrderNorm A freq (fun m => k • L m) (k • x) = carlemanOrderNorm A freq L x := by
  apply congrArg (carlemanNorm A freq)
  funext m
  unfold orderReadoutNorm
  apply le_antisymm
  · apply le_iInf
    intro y
    have h : (k • L m) y.val = k • x := by
      change k • L m y.val = k • x
      rw [y.property]
    exact iInf_le _ (⟨y.val,h⟩ : {y : H m // (k • L m) y = k • x})
  · apply le_iInf
    intro y
    have h : L m y.val = x := by
      have h' : k • L m y.val = k • x := y.property
      have he := congrArg (fun u : E => k⁻¹ • u) h'
      simpa only [smul_smul,inv_mul_cancel₀ hk,one_smul] using he
    exact iInf_le _ (⟨y.val,h⟩ : {y : H m // L m y = x})

end ChaplyginBlowup.Newton
