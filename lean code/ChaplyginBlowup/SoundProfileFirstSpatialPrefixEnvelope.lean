import ChaplyginBlowup.LeadingProfileCylinderExponentialCost
import ChaplyginBlowup.SoundProfileFirstPrefixExponentialCost

/-! The common bound for the same leading wave and its actual second
sound component, before the general induction begins. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13000000 in
theorem closedFirstSpatialPrefixBudget_le_exp :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {Cg Ct Cs A r ρ H L frameNorm w R Dpos dY Δinv Jinv Δ Jdet H₂ H₀ d C B U UA : ℝ}
      {m₀ : Space} (N : ℕ) (Cz : ℕ → ℝ),
      1 ≤ U → 0 ≤ Cg → 0 ≤ Ct → 0 ≤ Cs → 0 ≤ A → 1+A ≤ UA → UA ≤ U →
      1 ≤ r → r ≤ Real.exp U → 1 ≤ ρ → ρ ≤ Real.exp U →
      0 ≤ H → H ≤ Real.exp U → 0 ≤ L → L ≤ Real.exp U →
      0 ≤ frameNorm → frameNorm ≤ Real.exp U → 0 ≤ w → w ≤ (3:ℝ)/2 → 1 ≤ R →
      0 ≤ Dpos → Dpos ≤ Real.exp U → 0 ≤ dY → dY ≤ Real.exp U →
      0 ≤ Δinv → Δinv ≤ Real.exp U → 0 ≤ Jinv → Jinv ≤ Real.exp U →
      0 ≤ Δ → Δ ≤ Real.exp U → 0 ≤ Jdet → Jdet ≤ Real.exp U →
      0 ≤ H₂ → H₂ ≤ Real.exp U → 0 ≤ H₀ → H₀ ≤ Real.exp U →
      0 < d → d⁻¹ ≤ Real.exp U → m₀ ≠ 0 → ‖m₀‖⁻¹ ≤ Real.exp U →
      0 ≤ C → C ≤ Real.exp U → 0 ≤ B → B ≤ Real.exp U →
      (∀ j ≤ N+1, 0 ≤ Cz j ∧ Cz j ≤ Real.exp U) →
      let Q := ((N+1:ℕ):ℝ)+1
      let θ := (2*Q)⁻¹
      let lead := closedLeadingProfileCylinderWordCosts Cg Ct A r ρ H L θ frameNorm w R Dpos dY
        Δinv Jinv Δ Jdet H₂ H₀ (N+1)
      let D₁ := lead.1
      let A₁ := lead.2.1
      let r₁ := lead.2.2
      let A₂ := A₁+θ*(1+A₁)
      let F := closedFirstAcousticDriveWordCap (N+1) Cz (fun _ => D₁)
      let ac := closedLongitudinalStepArrayBudget Cs A₁ r₁ θ H d C B F F m₀
      let V := (171+15*Cg*(2:ℝ)^32+2*Real.exp 1)*Q^31*U
      let U₁ := (272+10*Ct*(2:ℝ)^31)*Q^18*V
      let U₂ := (C₀+14+Cs*(2:ℝ)^32*Q^15)*((56+2*Q)*U₁)
      0 ≤ D₁ →
      1+A₂ ≤ 2*Q*(UA*Real.exp 1) ∧
      max r₁ ac.2 ≤ Real.exp U₂ ∧ max D₁ (max 0 ac.1) ≤ Real.exp U₂ := by
  obtain ⟨C₀,hC₀,combine⟩ := closedFirstSoundPrefix_costs_le_exp
  refine ⟨C₀,hC₀,?_⟩
  intro Cg Ct Cs A r ρ H L frameNorm w R Dpos dY Δinv Jinv Δ Jdet H₂ H₀ d C B U UA m₀ N Cz
    hU hCg hCt hCs hA hAUA hUA hr hrU hρ hρU hH hHU hL hLU hFrame hFrameU hw hw' hR
    hDpos hDposU hdY hdYU hΔinv hΔinvU hJinv hJinvU hΔ hΔU hJdet hJdetU h₂ h₂U h₀ h₀U
    hd hdU hm hmU hC hCU hB hBU hCz Q θ lead D₁ A₁ r₁ A₂ F ac V U₁ U₂ hD₁
  have hAU : A ≤ U := (le_add_of_nonneg_left zero_le_one).trans (hAUA.trans hUA)
  have hU₀ := zero_le_one.trans hU
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg (N+1))
  have hQ₀ := zero_le_one.trans hQ
  have hθ : 0 ≤ θ := inv_nonneg.mpr (by positivity)
  have hθeq : 2*Q*θ ≤ 1 := (mul_inv_cancel₀ (by positivity : 2*Q ≠ 0)).le
  obtain ⟨hD,hRd⟩ := closedLeadingProfileCylinderWordCosts_le_exp (N+1) hU hCg hCt hA hAU
    hr hrU hρ hρU hH hHU hL hLU hFrame hFrameU hw hw' hR
    hDpos hDposU hdY hdYU hΔinv hΔinvU hJinv hJinvU hΔ hΔU hJdet hJdetU h₂ h₂U h₀ h₀U
  have hExp := closedLeadingProfileCylinderWordCosts_exponent_le (Cg := Cg) (Ct := Ct) (r := r) (ρ := ρ)
    (H := H) (L := L) (frameNorm := frameNorm) (w := w) (R := R) (Dpos := Dpos) (dY := dY)
    (Δinv := Δinv) (Jinv := Jinv) (Δ := Δ) (Jdet := Jdet) (H₂ := H₂) (H₀ := H₀) (N := N+1) hA hθ hθeq
  let UA₁ := Q*(UA*Real.exp 1)
  have hA₁ : 0 ≤ A₁ := hA.trans (le_max_left _ _)
  have hr₁ : 1 ≤ r₁ := hr.trans (le_max_left _ _)
  have hA₁cap : 1+A₁ ≤ UA₁ := hExp.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAUA (Real.exp_nonneg _)) hQ₀)
  have hFactor : 2+2*Real.exp 1 ≤ 171+15*Cg*(2:ℝ)^32+2*Real.exp 1 :=
    by linarith only [mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (15:ℝ)) hCg) (by positivity : 0 ≤ (2:ℝ)^32)]
  have hUQV : (2+2*Real.exp 1)*(Q^31*U) ≤ V :=
    (mul_le_mul_of_nonneg_right hFactor (by positivity)).trans_eq (by dsimp only [V]; ring)
  have hQ31 : 1 ≤ Q^31 := one_le_pow₀ hQ
  have hQQ31 : Q ≤ Q^31 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 31 by decide)
  have h2UV : 2*U ≤ V := by
    have h₁ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2+2*Real.exp 1 by linarith only [Real.exp_nonneg 1]) hU₀
    have h₂ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hU₀ hQ31) (by positivity : 0 ≤ 2+2*Real.exp 1)
    exact h₁.trans (h₂.trans hUQV)
  have hAV : UA₁ ≤ V := by
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUA (Real.exp_nonneg 1)) hQ₀
    have h₂ := mul_le_mul_of_nonneg_right hQQ31 (mul_nonneg hU₀ (Real.exp_nonneg 1))
    have h₃ := mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 2+2*Real.exp 1 by linarith only [Real.exp_nonneg 1])
      (by positivity : 0 ≤ Q^31*U)
    calc
      _ ≤ Q^31*(U*Real.exp 1) := h₁.trans h₂
      _ = Real.exp 1*(Q^31*U) := by ring
      _ ≤ _ := h₃.trans hUQV
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ 2*U).trans h2UV
  have hVU₁ : V ≤ U₁ := by
    have hCo : 1 ≤ 272+10*Ct*(2:ℝ)^31 := by
      linarith only [mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (10:ℝ)) hCt) (by positivity : 0 ≤ (2:ℝ)^31)]
    have hProduct : 1 ≤ (272+10*Ct*(2:ℝ)^31)*Q^18 :=
      one_le_mul_of_one_le_of_one_le hCo (one_le_pow₀ hQ)
    exact le_mul_of_one_le_left hV₀ hProduct
  have h24 : 24*Q*V ≤ U₁ := by
    have hQ18 : Q ≤ Q^18 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 18 by decide)
    have hK : 24 ≤ 272+10*Ct*(2:ℝ)^31 := by
      linarith only [mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (10:ℝ)) hCt) (by positivity : 0 ≤ (2:ℝ)^31)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hK hQ18 hQ₀ (by positivity)) hV₀
  have hUU₁ : U ≤ U₁ := (le_mul_of_one_le_left hU₀ (by norm_num : (1:ℝ) ≤ 2)).trans (h2UV.trans hVU₁)
  have hLift : Real.exp U ≤ Real.exp U₁ := Real.exp_le_exp.mpr hUU₁
  have hH₁ : 1+H ≤ Real.exp U₁ := by
    have hTwo := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
    calc
      _ ≤ Real.exp U+Real.exp U := add_le_add (Real.one_le_exp hU₀) hHU
      _ = Real.exp U*2 := by ring
      _ ≤ Real.exp U*Real.exp U := mul_le_mul_of_nonneg_left hTwo (Real.exp_nonneg _)
      _ = Real.exp (2*U) := by rw [two_mul,Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (h2UV.trans hVU₁)
  obtain ⟨ha₂,hRad,hCaps⟩ := combine (Cs := Cs) (U := U₁) (UA := UA₁) N Cz (hU.trans hUU₁) hCs
    hA₁ hA₁cap (hAV.trans hVU₁) hr₁ hH hd hm hC hB hD₁
    (hRd.trans (Real.exp_le_exp.mpr h24)) hH₁ (hdU.trans hLift) (hmU.trans hLift)
    (hCU.trans hLift) (hBU.trans hLift) hD (fun j hj => ⟨(hCz j hj).1,(hCz j hj).2.trans hLift⟩)
  refine ⟨ha₂.trans_eq (by dsimp only [UA₁]; ring),?_,hCaps⟩
  apply hRad.trans (Real.exp_le_exp.mpr ?_)
  have hS : 0 ≤ Cs*(2:ℝ)^32*Q^15 := by positivity
  have hWeight : 0 ≤ (56+2*Q)*U₁ := by positivity [hV₀.trans hVU₁]
  exact mul_le_mul_of_nonneg_right (by linarith only [hS]) hWeight

end ChaplyginBlowup.Acoustic
