import ChaplyginBlowup.SoundProfilePreparedSoundSplit
import ChaplyginBlowup.SoundProfileFirstAcousticHessian

/-! The physical enthalpy split of the actual completed finite state,
at a fixed point of the original closed window. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 18000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_split {T w R freq : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hfq : 0 < freq) {X normal a v : SpaceTime → Space} {K : Set Space}
    {c φ : SpaceTime → ℝ} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (t : Icc (0:ℝ) T) (x : Space) (strength : ℝ) (u : Space) (hAmp : a (t,x) = strength • u) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let c₀ (y : Space) := c (t,y)
    let c₁ (y : Space) := (U (t,y)).snd
    let φ₀ (y : Space) := φ (t,y)
    let b₀ (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫/(c z*‖normal z‖^2)
    let b (y : Space) := b₀ (t,y)
    let r (y : Space) := (freq^2)⁻¹*(P.mean 2 (t,y)).snd+
      ∑ i ∈ Finset.Icc 3 N, (freq⁻¹)^i*(V i (phaseGraph freq φ (t,y))).snd
    let g := normalizedPrimitive (2*Real.pi) f
    let d := c₁-c₀
    let H (k : Space → ℝ) := fderiv ℝ (gradient k) x
    let h (k : Space → ℝ) (y : Space) := (1-k y^2)/2
    let s := ⟪normal (t,x),velocityJacobian v (t,x) u⟫*deriv f (freq*φ (t,x))
    ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ z ∈ S, c z ≠ 0 ∧ normal z ≠ 0) → normal (t,x) = gradient φ₀ x →
    (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = b₀ z*g β) →
    ∃ E : Space →L[ℝ] Space,
      H (h c₁)-H (h c₀) = leadingPacketEnthalpyHessian (normal (t,x)) strength s+E ∧
      ‖E‖ ≤ |c₀ x| * (‖secondSoundProfileHessianRemainder freq b φ₀ g x‖+‖H r‖)+
        |d x| * ‖H c₁‖+‖gradient d x‖*‖gradient c₀ x‖+
        ‖gradient c₀ x+gradient d x‖*‖gradient d x‖ := by
  intro I S V U c₀ c₁ φ₀ b₀ b r g d H h s hU hv hc ha hb hφ hf hNonzero hPhase hP₂
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (W : SpaceTime → F)
      (hW : ContDiffOn ℝ ∞ W S) : ContDiff ℝ ∞ (fun y : Space => W (t,y)) := by
    apply contDiffOn_univ.mp
    exact hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩)
  have hc₀ : ContDiff ℝ ∞ c₀ := by simpa only [c₀] using slice c hc
  have hc₁ : ContDiff ℝ ∞ c₁ := by simpa only [c₁] using (slice U hU).snd
  have hΦ : ContDiff ℝ ∞ φ₀ := by simpa only [φ₀] using slice φ hφ
  have hv₀ : ContDiff ℝ ∞ (fun y : Space => v (t,y)) := slice v hv
  have hJ : ContDiff ℝ ∞ (fun y : Space => velocityJacobian v (t,y)) := hv₀.fderiv_right (by simp)
  have hn : ContDiff ℝ ∞ (fun y : Space => normal (t,y)) := slice normal hb
  have hAct := hJ.clm_apply (slice a ha)
  have hBn : ContDiff ℝ ∞ b := by
    change ContDiff ℝ ∞ (fun y : Space =>
      2*⟪normal (t,y),velocityJacobian v (t,y) (a (t,y))⟫/(c₀ y*‖normal (t,y)‖^2))
    have hInner := ContDiff.inner ℝ hn hAct
    refine (contDiff_const.mul hInner).div (hc₀.mul (ContDiff.norm_sq ℝ hn)) ?_
    intro y
    obtain ⟨hc',hb'⟩ := hNonzero (t,y) ⟨t.property,mem_univ _⟩
    exact mul_ne_zero hc' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb'))
  let F : ℝ × ℝ → ℝ := f ∘ Prod.snd
  have hg : ContDiff ℝ ∞ g :=
    (normalizedPrimitive_joint_contDiff (F := F) (show 0 ≤ 2*Real.pi by positivity) (hf.comp contDiff_snd)).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun β : ℝ => ((0:ℝ),β)))
  let lead (y : Space) := (freq^2)⁻¹*(b y*scalarPhaseEval freq φ₀ g y)
  have hLead : ContDiff ℝ ∞ lead := contDiff_const.mul (hBn.mul (hg.comp (contDiff_const.mul hΦ)))
  have hSplit := (P.phaseGraph_sound_split (freq := freq) hN hP₂).1
  have hDecomp : c₁ = c₀+(lead+r) := by
    funext y
    have hRead := hSplit (show ((t:ℝ),y) ∈ S from ⟨t.property,mem_univ _⟩)
    change c₁ y = c₀ y+lead y+r y at hRead
    change c₁ y = c₀ y+(lead y+r y)
    rw [hRead,add_assoc]
  have hr : ContDiff ℝ ∞ r := by
    have he : r = c₁-c₀-lead := by rw [hDecomp]; abel
    rw [he]
    exact (hc₁.sub hc₀).sub hLead
  have hCoeff : b x = 2*⟪gradient φ₀ x,velocityJacobian v (t,x) (a (t,x))⟫/(c₀ x*‖gradient φ₀ x‖^2) := by
    dsimp only [b,b₀,c₀]
    rw [hPhase]
  have hcPos : c₀ x ≠ 0 := (hNonzero (t,x) ⟨t.property,mem_univ _⟩).1
  obtain ⟨E,hE,hBound⟩ := exists_enthalpyHessian_split_of_firstAcousticSound hfq hc₀ hBn hΦ hr hf hcPos
    (velocityJacobian v (t,x)) (a (t,x)) u strength hAmp hCoeff
  have hd : d = lead+r := by dsimp only [d]; rw [hDecomp]; abel
  have hSound : c₀+(lead+r) = c₁ := hDecomp.symm
  refine ⟨E,?_,?_⟩
  · change H (h (c₀+(lead+r)))-H (h c₀) = leadingPacketEnthalpyHessian (gradient φ₀ x) strength
      (⟪gradient φ₀ x,velocityJacobian v (t,x) u⟫*deriv f (freq*φ (t,x)))+E at hE
    rw [hSound,← hPhase] at hE
    exact hE
  · change ‖E‖ ≤ |c₀ x| * (‖secondSoundProfileHessianRemainder freq b φ₀ g x‖+‖H r‖)+
      |(lead+r) x| * ‖H (c₀+(lead+r))‖+‖gradient (lead+r) x‖*‖gradient c₀ x‖+
      ‖gradient c₀ x+gradient (lead+r) x‖*‖gradient (lead+r) x‖ at hBound
    rw [hSound,← hd] at hBound
    exact hBound

end ChaplyginBlowup.Acoustic
