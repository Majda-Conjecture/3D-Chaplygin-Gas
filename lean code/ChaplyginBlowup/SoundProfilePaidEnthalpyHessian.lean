import ChaplyginBlowup.SoundProfilePreparedEnthalpyHessian
import ChaplyginBlowup.SoundProfileFirstAngularJetBudget
import ChaplyginBlowup.SoundProfileEnthalpyRemainderCost
import ChaplyginBlowup.SoundProfileSoundSumLowJets

/-! Quantitative signed Hessian of one completed finite phase graph.
The regularity and jet hypotheses refer to its own second sound and slow tail. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 8000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_and_sound_jets
    {T w R freq B B₁ B₂ P₁ P₂ F F₁ R₀ R₁ R₂ C₀ C₁ C₂ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hfq : 1 ≤ freq) {X normal a v : SpaceTime → Space} {K : Set Space}
    {c φ : SpaceTime → ℝ} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (t : Icc (0:ℝ) T) (x : Space) (strength : ℝ) (u : Space) (hAmp : a (t,x) = strength • u) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let c₀ (y : Space) := c (t,y)
    let c₁ (y : Space) := (U (t,y)).snd
    let φ₀ (y : Space) := φ (t,y)
    let b₀ (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫/(c z*‖normal z‖^2)
    let b (y : Space) := b₀ (t,y)
    let g := normalizedPrimitive (2*Real.pi) f
    let r (y : Space) := (freq^2)⁻¹*(P.mean 2 (t,y)).snd+
      ∑ i ∈ Finset.Icc 3 N, (freq⁻¹)^i*(V i (phaseGraph freq φ (t,y))).snd
    let H (k : Space → ℝ) := fderiv ℝ (gradient k) x
    let h (k : Space → ℝ) (y : Space) := (1-k y^2)/2
    let s := ⟪normal (t,x),velocityJacobian v (t,x) u⟫*deriv f (freq*φ (t,x))
    let G := 2*(2*Real.pi)*F
    let Rlead := F*(2*B₁*P₁+B*P₂)+G*B₂
    let D₀ := B*G+R₀
    let D₁ := G*B₁+B*F*P₁+R₁
    let D₂ := C₂+(B*F₁*P₁^2+2*Rlead)+R₂
    let C := C₀*(Rlead+R₂)+D₀*D₂+2*C₁*D₁+D₁^2
    ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ z ∈ S, c z ≠ 0 ∧ normal z ≠ 0) → normal (t,x) = gradient φ₀ x →
    (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = b₀ z*g β) →
    Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
    (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
    |b x| ≤ B → ‖gradient b x‖ ≤ B₁ → ‖H b‖ ≤ B₂ → ‖gradient φ₀ x‖ ≤ P₁ → ‖H φ₀‖ ≤ P₂ →
    |c₀ x| ≤ C₀ → ‖gradient c₀ x‖ ≤ C₁ → ‖H c₀‖ ≤ C₂ →
    ContDiff ℝ ∞ r → |r x| ≤ R₀*(freq^2)⁻¹ → ‖gradient r x‖ ≤ R₁*(freq^2)⁻¹ → ‖H r‖ ≤ R₂*freq⁻¹ →
    (|(c₁-c₀) x| ≤ D₀*(freq^2)⁻¹ ∧ ‖gradient (c₁-c₀) x‖ ≤ D₁*freq⁻¹ ∧
      |c₁ x| ≤ C₀+D₀ ∧ ‖gradient c₁ x‖ ≤ C₁+D₁ ∧ ‖H c₁‖ ≤ D₂) ∧
    ∃ E : Space →L[ℝ] Space,
      H (h c₁)-H (h c₀) = leadingPacketEnthalpyHessian (normal (t,x)) strength s+E ∧
      ‖E‖ ≤ C*(freq⁻¹+(freq^2)⁻¹) := by
  intro S V U c₀ c₁ φ₀ b₀ b g r H h s G Rlead D₀ D₁ D₂ C hUs hv hc ha hm hφ hf hNonzero hNormal hSound
    hPer hMean hF hF₁ hB hB₁ hB₂ hP₁ hP₂ hC₀ hC₁ hC₂ hr hR₀ hR₁ hR₂
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : SpaceTime → E)
      (hW : ContDiffOn ℝ ∞ W S) : ContDiff ℝ ∞ (fun y : Space => W (t,y)) :=
    contDiffOn_univ.mp (hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have hc₀ : ContDiff ℝ ∞ c₀ := hSlice c hc
  have hφ₀ : ContDiff ℝ ∞ φ₀ := hSlice φ hφ
  have hJ : ContDiff ℝ ∞ (fun y : Space => velocityJacobian v (t,y)) := (hSlice v hv).fderiv_right (by simp)
  have hb : ContDiff ℝ ∞ b := by
    refine (contDiff_const.mul (ContDiff.inner ℝ (hSlice normal hm) (hJ.clm_apply (hSlice a ha)))).div
      (hc₀.mul (ContDiff.norm_sq ℝ (hSlice normal hm))) ?_
    intro y
    obtain ⟨hc',hn'⟩ := hNonzero (t,y) ⟨t.property,mem_univ y⟩
    exact mul_ne_zero hc' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn'))
  let lead (y : Space) := (freq^2)⁻¹*(b y*scalarPhaseEval freq φ₀ g y)
  let Fxy : ℝ × ℝ → ℝ := f ∘ Prod.snd
  have hg : ContDiff ℝ ∞ g :=
    (normalizedPrimitive_joint_contDiff (F := Fxy) (show 0 ≤ 2*Real.pi by positivity) (hf.comp contDiff_snd)).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun β : ℝ => ((0:ℝ),β)))
  have hLead : ContDiff ℝ ∞ lead := contDiff_const.mul (hb.mul (hg.comp (contDiff_const.mul hφ₀)))
  have hDecomp : c₁ = c₀+(lead+r) := by
    funext y
    have hId := (P.phaseGraph_sound_split (freq := freq) hN hSound).1
      (show ((t:ℝ),y) ∈ S from ⟨t.property,mem_univ _⟩)
    change c₁ y = c₀ y+lead y+r y at hId
    change c₁ y = c₀ y+(lead y+r y)
    exact hId.trans (add_assoc _ _ _)
  let d := c₁-c₀
  have hd : d = lead+r := by dsimp only [d]; rw [hDecomp]; abel
  let ELead := secondSoundProfileHessianRemainder freq b φ₀ g x
  obtain ⟨hV,hG,hR,hH⟩ := firstAcousticSound_spatialJetCosts hfq hb hφ₀ hf hPer hMean hF hF₁ x hB hB₁ hB₂ hP₁ hP₂
  obtain ⟨hdV,hdG,hFin⟩ := soundProfileSoundSum_spatialJetCosts hfq hc₀ hLead hr x hV hG hH hR₀ hR₁ hR₂ hC₂
  have hdV' : |d x| ≤ D₀*(freq^2)⁻¹ := by rw [hd]; exact hdV
  have hdG' : ‖gradient d x‖ ≤ D₁*freq⁻¹ := by rw [hd]; exact hdG
  have hFin' : ‖H c₁‖ ≤ D₂ := by rw [hDecomp]; exact hFin
  have hfpos := zero_lt_one.trans_le hfq
  have hD₀ : 0 ≤ D₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hdV') (inv_pos.mpr (sq_pos_of_pos hfpos))
  have hD₁ : 0 ≤ D₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hdG') (inv_pos.mpr hfpos)
  have hR₂' : 0 ≤ R₂ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hR₂) (inv_pos.mpr hfpos)
  have hTail : ‖H r‖ ≤ R₂*(freq⁻¹+(freq^2)⁻¹) := hR₂.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg _))) hR₂')
  obtain ⟨E,hEq,hErr⟩ := P.phaseGraph_enthalpyHessian_split hN hfpos t x strength u hAmp hUs hv hc ha hm hφ hf
    hNonzero hNormal hSound
  have error : ‖E‖ ≤ C*(freq⁻¹+(freq^2)⁻¹) :=
    firstAcousticHessian_remainder_le hfq ELead E (H c₁) (gradient c₀ x) (gradient d x)
      hC₀ hC₁ hFin' hD₀ hD₁ hdV' hdG' hR (H r) hTail hErr
  have hδ₁ : freq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfq
  have hδ₂ : (freq^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hfq)
  have sumEq : c₁ = c₀+d := by dsimp only [d]; abel
  have dDiff : Differentiable ℝ d := by rw [hd]; exact (hLead.add hr).differentiable (by simp)
  have sumGrad : gradient c₁ = gradient c₀+gradient d :=
    (congrArg gradient sumEq).trans (gradient_add_of_differentiable (hc₀.differentiable (by simp)) dDiff)
  have value := (abs_add_le (c₀ x) (d x)).trans (add_le_add hC₀ (hdV'.trans (mul_le_of_le_one_right hD₀ hδ₂)))
  have grad := (norm_add_le (gradient c₀ x) (gradient d x)).trans
    (add_le_add hC₁ (hdG'.trans (mul_le_of_le_one_right hD₁ hδ₁)))
  exact ⟨⟨hdV',hdG',(congrArg (fun p : Space → ℝ => |p x|) sumEq).le.trans value,
    (congrArg (fun v : Space → Space => ‖v x‖) sumGrad).le.trans grad,hFin'⟩,E,hEq,error⟩

set_option maxHeartbeats 8000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_remainder_bound
    {T w R freq B B₁ B₂ P₁ P₂ F F₁ R₀ R₁ R₂ C₀ C₁ C₂ : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hfq : 1 ≤ freq) {X normal a v : SpaceTime → Space} {K : Set Space}
    {c φ : SpaceTime → ℝ} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (t : Icc (0:ℝ) T) (x : Space) (strength : ℝ) (u : Space) (hAmp : a (t,x) = strength • u) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let c₀ (y : Space) := c (t,y)
    let c₁ (y : Space) := (U (t,y)).snd
    let φ₀ (y : Space) := φ (t,y)
    let b₀ (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫/(c z*‖normal z‖^2)
    let b (y : Space) := b₀ (t,y)
    let g := normalizedPrimitive (2*Real.pi) f
    let r (y : Space) := (freq^2)⁻¹*(P.mean 2 (t,y)).snd+
      ∑ i ∈ Finset.Icc 3 N, (freq⁻¹)^i*(V i (phaseGraph freq φ (t,y))).snd
    let H (k : Space → ℝ) := fderiv ℝ (gradient k) x
    let h (k : Space → ℝ) (y : Space) := (1-k y^2)/2
    let s := ⟪normal (t,x),velocityJacobian v (t,x) u⟫*deriv f (freq*φ (t,x))
    let G := 2*(2*Real.pi)*F
    let Rlead := F*(2*B₁*P₁+B*P₂)+G*B₂
    let D₀ := B*G+R₀
    let D₁ := G*B₁+B*F*P₁+R₁
    let D₂ := C₂+(B*F₁*P₁^2+2*Rlead)+R₂
    let C := C₀*(Rlead+R₂)+D₀*D₂+2*C₁*D₁+D₁^2
    ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ z ∈ S, c z ≠ 0 ∧ normal z ≠ 0) → normal (t,x) = gradient φ₀ x →
    (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = b₀ z*g β) →
    Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
    (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
    |b x| ≤ B → ‖gradient b x‖ ≤ B₁ → ‖H b‖ ≤ B₂ → ‖gradient φ₀ x‖ ≤ P₁ → ‖H φ₀‖ ≤ P₂ →
    |c₀ x| ≤ C₀ → ‖gradient c₀ x‖ ≤ C₁ → ‖H c₀‖ ≤ C₂ →
    ContDiff ℝ ∞ r → |r x| ≤ R₀*(freq^2)⁻¹ → ‖gradient r x‖ ≤ R₁*(freq^2)⁻¹ → ‖H r‖ ≤ R₂*freq⁻¹ →
    ∃ E : Space →L[ℝ] Space,
      H (h c₁)-H (h c₀) = leadingPacketEnthalpyHessian (normal (t,x)) strength s+E ∧
      ‖E‖ ≤ C*(freq⁻¹+(freq^2)⁻¹) := by
  intro S V U c₀ c₁ φ₀ b₀ b g r H h s G Rlead D₀ D₁ D₂ C hUs hv hc ha hm hφ hf hNonzero hNormal hSound
    hPer hMean hF hF₁ hB hB₁ hB₂ hP₁ hP₂ hC₀ hC₁ hC₂ hr hR₀ hR₁ hR₂
  exact (P.phaseGraph_enthalpyHessian_and_sound_jets hN hfq t x strength u hAmp hUs hv hc ha hm hφ hf
    hNonzero hNormal hSound hPer hMean hF hF₁ hB hB₁ hB₂ hP₁ hP₂ hC₀ hC₁ hC₂ hr hR₀ hR₁ hR₂).2

end ChaplyginBlowup.Acoustic
