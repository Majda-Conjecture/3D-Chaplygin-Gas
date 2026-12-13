import ChaplyginBlowup.SoundProfileFirstSpatialPrefixEnvelope
import ChaplyginBlowup.SoundProfileFirstPrefixFromSpatialLeading

/-! Read the common budget on the actual first prefix returned by the
spatial-leading constructor. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13000000 in
theorem ClosedSoundProfilePrefix.first_cost_envelope :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {T w R : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
      {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
      (P : ClosedSoundProfilePrefix T w R N 2 X normal K old φ amp leading)
      {Cg Ct Cs A r ρ H L frameNorm Dpos dY Δinv Jinv Δ Jdet H₂ H₀ d C B U UA : ℝ}
      {m₀ : Space} (Cz : ℕ → ℝ),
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
      let F := closedFirstAcousticDriveWordCap (N+1) Cz (fun _ => D₁)
      let ac := closedLongitudinalStepArrayBudget Cs A₁ r₁ θ H d C B F F m₀
      let V := (171+15*Cg*(2:ℝ)^32+2*Real.exp 1)*Q^31*U
      let U₁ := (272+10*Ct*(2:ℝ)^31)*Q^18*V
      let U₂ := (C₀+14+Cs*(2:ℝ)^32*Q^15)*((56+2*Q)*U₁)
      P.A = A₁+θ*(1+A₁) → P.r = max r₁ ac.2 → P.meanCap = 0 →
      P.oscillationCap = (fun i _ => if i=1 then D₁ else max 0 ac.1) →
      1+P.A ≤ 2*Q*(UA*Real.exp 1) ∧ P.r ≤ Real.exp U₂ ∧
        ∀ i j, P.meanCap i j ≤ Real.exp U₂ ∧ P.oscillationCap i j ≤ Real.exp U₂ := by
  obtain ⟨C₀,hC₀,pay⟩ := closedFirstSpatialPrefixBudget_le_exp
  refine ⟨C₀,hC₀,?_⟩
  intro T w R N X normal K old φ amp leading P Cg Ct Cs A r ρ H L frameNorm Dpos dY Δinv Jinv
    Δ Jdet H₂ H₀ d C B U UA m₀ Cz hU hCg hCt hCs hA hAUA hUA hr hrU hρ hρU hH hHU hL hLU
    hFrame hFrameU hw hw' hR hDpos hDposU hdY hdYU hΔinv hΔinvU hJinv hJinvU hΔ hΔU hJdet hJdetU
    h₂ h₂U h₀ h₀U hd hdU hm hmU hC hCU hB hBU hCz Q θ lead D₁ A₁ r₁ F ac V U₁ U₂ hPA hPr hPM hPO
  have hD₁ := (P.caps_nonneg 1 0).2
  rw [hPO] at hD₁
  simp only [ite_true] at hD₁
  obtain ⟨hA₂,hRadius,hCap⟩ := pay N Cz hU hCg hCt hCs hA hAUA hUA hr hrU hρ hρU
    hH hHU hL hLU hFrame hFrameU hw hw' hR hDpos hDposU hdY hdYU hΔinv hΔinvU hJinv hJinvU
    hΔ hΔU hJdet hJdetU h₂ h₂U h₀ h₀U hd hdU hm hmU hC hCU hB hBU hCz hD₁
  refine ⟨?_,?_,?_⟩
  · rw [hPA]
    exact hA₂
  · rw [hPr]
    exact hRadius
  · intro i j
    rw [hPM,hPO]
    refine ⟨Real.exp_nonneg _,?_⟩
    change (if i=1 then D₁ else max 0 ac.1) ≤ Real.exp U₂
    split
    · exact (le_max_left _ _).trans hCap
    · exact (le_max_right _ _).trans hCap

end ChaplyginBlowup.Acoustic
