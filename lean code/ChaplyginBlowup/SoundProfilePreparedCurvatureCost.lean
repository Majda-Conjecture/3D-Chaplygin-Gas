import ChaplyginBlowup.SoundProfilePaidEnthalpyHessian
import ChaplyginBlowup.SoundProfilePreparedTailBudget

/-! Read the interior Hessian estimate directly from the same completed
prefix. The cost of the slow tail is computed from its actual arrays. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle DerivativeWeight

set_option maxHeartbeats 7500000 in
theorem ClosedSoundProfilePrefix.phaseGraph_sound_jets_and_enthalpyHessian_of_completedWords
    {T w R freq Peak D B B₁ B₂ F F₁ C₀ C₁ C₂ : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 2 ≤ N) (hfq : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hD : 0 ≤ D)
    {X normal a v : SpaceTime → Space} {K : Set Space}
    {c φ : SpaceTime → ℝ} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (t : Icc (0:ℝ) T) (x : Space) (strength : ℝ) (u : Space) (hAu : a (t,x) = strength • u) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let c₀ (y : Space) := c (t,y)
    let c₁ (y : Space) := (U (t,y)).snd
    let φ₀ (y : Space) := φ (t,y)
    let b₀ (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫/(c z*‖normal z‖^2)
    let b (y : Space) := b₀ (t,y)
    let g := normalizedPrimitive (2*Real.pi) f
    let H (k : Space → ℝ) := fderiv ℝ (gradient k) x
    let h (k : Space → ℝ) (y : Space) := (1-k y^2)/2
    let s := ⟪normal (t,x),velocityJacobian v (t,x) u⟫*deriv f (freq*φ (t,x))
    let W := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(16*weight 2 P.A P.r)
    let M := W*P.meanCap 2 0
    let C := W*(1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j))
    let J := ((Finset.Icc 3 N).card:ℝ)
    let R₀ := M+J*C
    let R₁ := M+J*C*D
    let R₂ := M+J*2*C*D^2
    let G := 2*(2*Real.pi)*F
    let Rlead := F*(2*B₁*D+B*D^2)+G*B₂
    let D₀ := B*G+R₀
    let D₁ := G*B₁+B*F*D+R₁
    let D₂ := C₂+(B*F₁*D^2+2*Rlead)+R₂
    let Cerr := C₀*(Rlead+R₂)+D₀*D₂+2*C₁*D₁+D₁^2
    ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ z ∈ S, c z ≠ 0 ∧ normal z ≠ 0) → normal (t,x) = gradient φ₀ x →
    (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = b₀ z*g β) →
    Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
    (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
    |b x| ≤ B → ‖gradient b x‖ ≤ B₁ → ‖H b‖ ≤ B₂ →
    (∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ₀ y)) x‖ ≤ D^i) →
    |c₀ x| ≤ C₀ → ‖gradient c₀ x‖ ≤ C₁ → ‖H c₀‖ ≤ C₂ →
    (|(c₁-c₀) x| ≤ D₀*(freq^2)⁻¹ ∧ ‖gradient (c₁-c₀) x‖ ≤ D₁*freq⁻¹ ∧
      |c₁ x| ≤ C₀+D₀ ∧ ‖gradient c₁ x‖ ≤ C₁+D₁ ∧ ‖H c₁‖ ≤ D₂) ∧
    ∃ E : Space →L[ℝ] Space,
      H (h c₁)-H (h c₀) = leadingPacketEnthalpyHessian (normal (t,x)) strength s+E ∧
      ‖E‖ ≤ Cerr*(freq⁻¹+(freq^2)⁻¹) := by
  intro S V U c₀ c₁ φ₀ b₀ b g H h s W M C J R₀ R₁ R₂ G Rlead D₀ D₁ D₂ Cerr
    hUs hv hc ha hm hφ hf hNonzero hNormal hSound hPer hMean hF hF₁ hB hB₁ hB₂ hφJet hC₀ hC₁ hC₂
  have hφ₀ : ContDiff ℝ ∞ φ₀ := contDiffOn_univ.mp
    (hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  let r (y : Space) := (freq^2)⁻¹*(P.mean 2 (t,y)).snd+
    ∑ i ∈ Finset.Icc 3 N, (freq⁻¹)^i*(V i (phaseGraph freq φ (t,y))).snd
  obtain ⟨hr,hR₀,hR₁,hR₂⟩ := P.phaseGraph_soundTail_of_completedWords hN hT hPeak hAmp hfq hD t x hφ₀ hφJet
  have hM : 0 ≤ M := by
    have hMean := (P.caps_nonneg 2 0).1
    have hr := zero_le_one.trans P.radius_one_le
    dsimp only [M,W,weight]
    positivity
  have hf₀ := zero_lt_one.trans_le hfq
  have hδ : (freq^2)⁻¹ ≤ freq⁻¹ := inv_anti₀ hf₀
    (by simpa only [pow_one] using pow_le_pow_right₀ hfq (by decide : 1 ≤ 2))
  have hR₂' : ‖H r‖ ≤ R₂*freq⁻¹ := by
    refine hR₂.trans ?_
    calc
      M*(freq^2)⁻¹+J*2*C*D^2*freq⁻¹ ≤ M*freq⁻¹+J*2*C*D^2*freq⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left hδ hM) le_rfl
      _ = R₂*freq⁻¹ := by simp only [R₂,add_mul]
  let Gφ (y : Space) := (y,φ₀ y)
  let proj := snd ℝ Space ℝ
  have hGφ : ContDiff ℝ ∞ Gφ := contDiff_id.prodMk hφ₀
  have hφeq : φ₀ = proj ∘ Gφ := rfl
  have hOrd (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) : ‖iteratedFDeriv ℝ i φ₀ x‖ ≤ D^i := by
    rw [hφeq]
    refine (proj.norm_iteratedFDeriv_comp_left hGφ.contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)).trans ?_
    have hProj : ‖proj‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ Space ℝ
    exact (mul_le_of_le_one_left (norm_nonneg _) hProj).trans (hφJet i hi hi')
  have hφ₁ := hOrd 1 le_rfl (by decide)
  rw [norm_iteratedFDeriv_one,← toDual_gradient,(toDual ℝ Space).norm_map,pow_one] at hφ₁
  have hφ₂ : ‖H φ₀‖ ≤ D^2 := (norm_fderiv_gradient_le_iteratedFDeriv φ₀ hφ₀ x).trans (hOrd 2 (by decide) le_rfl)
  exact P.phaseGraph_enthalpyHessian_and_sound_jets hN hfq t x strength u hAu hUs hv hc ha hm hφ hf
    hNonzero hNormal hSound hPer hMean hF hF₁ hB hB₁ hB₂ hφ₁ hφ₂ hC₀ hC₁ hC₂ hr hR₀ hR₁ hR₂'

set_option maxHeartbeats 7500000 in
theorem ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_of_completedWords
    {T w R freq Peak D B B₁ B₂ F F₁ C₀ C₁ C₂ : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 2 ≤ N) (hfq : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hD : 0 ≤ D)
    {X normal a v : SpaceTime → Space} {K : Set Space}
    {c φ : SpaceTime → ℝ} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (t : Icc (0:ℝ) T) (x : Space) (strength : ℝ) (u : Space) (hAu : a (t,x) = strength • u) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let c₀ (y : Space) := c (t,y)
    let c₁ (y : Space) := (U (t,y)).snd
    let φ₀ (y : Space) := φ (t,y)
    let b₀ (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫/(c z*‖normal z‖^2)
    let b (y : Space) := b₀ (t,y)
    let g := normalizedPrimitive (2*Real.pi) f
    let H (k : Space → ℝ) := fderiv ℝ (gradient k) x
    let h (k : Space → ℝ) (y : Space) := (1-k y^2)/2
    let s := ⟪normal (t,x),velocityJacobian v (t,x) u⟫*deriv f (freq*φ (t,x))
    let W := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(16*weight 2 P.A P.r)
    let M := W*P.meanCap 2 0
    let C := W*(1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j))
    let J := ((Finset.Icc 3 N).card:ℝ)
    let R₀ := M+J*C
    let R₁ := M+J*C*D
    let R₂ := M+J*2*C*D^2
    let G := 2*(2*Real.pi)*F
    let Rlead := F*(2*B₁*D+B*D^2)+G*B₂
    let D₀ := B*G+R₀
    let D₁ := G*B₁+B*F*D+R₁
    let D₂ := C₂+(B*F₁*D^2+2*Rlead)+R₂
    let Cerr := C₀*(Rlead+R₂)+D₀*D₂+2*C₁*D₁+D₁^2
    ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ z ∈ S, c z ≠ 0 ∧ normal z ≠ 0) → normal (t,x) = gradient φ₀ x →
    (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = b₀ z*g β) →
    Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
    (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
    |b x| ≤ B → ‖gradient b x‖ ≤ B₁ → ‖H b‖ ≤ B₂ →
    (∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ₀ y)) x‖ ≤ D^i) →
    |c₀ x| ≤ C₀ → ‖gradient c₀ x‖ ≤ C₁ → ‖H c₀‖ ≤ C₂ →
    ∃ E : Space →L[ℝ] Space,
      H (h c₁)-H (h c₀) = leadingPacketEnthalpyHessian (normal (t,x)) strength s+E ∧
      ‖E‖ ≤ Cerr*(freq⁻¹+(freq^2)⁻¹) := by
  intro S V U c₀ c₁ φ₀ b₀ b g H h s W M C J R₀ R₁ R₂ G Rlead D₀ D₁ D₂ Cerr
    hUs hv hc ha hm hφ hf hNonzero hNormal hSound hPer hMean hF hF₁ hB hB₁ hB₂ hφJet hC₀ hC₁ hC₂
  exact (P.phaseGraph_sound_jets_and_enthalpyHessian_of_completedWords hT hN hfq hPeak hD hAmp t x strength u hAu
    hUs hv hc ha hm hφ hf hNonzero hNormal hSound hPer hMean hF hF₁ hB hB₁ hB₂ hφJet hC₀ hC₁ hC₂).2

end ChaplyginBlowup.Acoustic
