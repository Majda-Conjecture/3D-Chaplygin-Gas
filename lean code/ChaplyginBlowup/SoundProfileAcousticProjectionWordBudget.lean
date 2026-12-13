import ChaplyginBlowup.LongitudinalCoefficientFromGeometryWords
import ChaplyginBlowup.WeightedSlabJetNorm

/-! The longitudinal projection uses two factors of the physical normal
and a single reciprocal of its squared length. The reciprocal estimate
is applied at the chosen label, with no derivatives of the continuation. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

private def profileAcousticNormalBlock : Space →L[ℝ] Space →L[ℝ] (SoundState →L[ℝ] SoundState) :=
  ((compL ℝ Space (Space →L[ℝ] Space) (SoundState →L[ℝ] SoundState))
    (((compL ℝ SoundState Space SoundState) (inl ℝ Space ℝ)).comp
      ((compL ℝ SoundState Space Space).flip (fst ℝ Space ℝ)))).comp
    ((smulRightL ℝ Space Space).comp (innerSL ℝ (E := Space)))

private theorem profileAcousticNormalBlock_apply (d b : Space) (u : SoundState) :
    profileAcousticNormalBlock d b u = (⟪d,u.fst⟫ • b,0) := rfl

private theorem profileAcousticNormalBlock_norm_le (d b : Space) :
    ‖profileAcousticNormalBlock d b‖ ≤ ‖d‖*‖b‖ := by
  apply opNorm_le_bound _ (mul_nonneg (norm_nonneg d) (norm_nonneg b))
  intro u
  rw [profileAcousticNormalBlock_apply]
  apply norm_prod_le_iff.mpr
  constructor
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) (norm_nonneg d))) (norm_nonneg b) |>.trans_eq (by ring)
  · simp only [norm_zero]
    positivity

private theorem unitBilinear_slab_word_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T A r s U V : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (f : SpaceTime → E) (g : SpaceTime → F)
    (B : E →L[ℝ] F →L[ℝ] G) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖*‖y‖) (l : List SpaceTime) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Fg (z : SpaceTime) := B (f z) (g z)
    ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S →
    ContDiffOn ℝ ∞ Fg S ∧ ∀ z ∈ S,
      (∀ v : List SpaceTime, v.Sublist l → ‖orderedDerivativeWithin S v f z‖ ≤ U*weight v.length A r) →
      (∀ v : List SpaceTime, v.Sublist l → ‖orderedDerivativeWithin S v g z‖ ≤ V*weight v.length A s) →
      ‖orderedDerivativeWithin S l Fg z‖ ≤ (3*U*V)*weight l.length A (max r s) := by
  intro S Fg hf hg
  refine ⟨(B.contDiff.comp_contDiffOn hf).clm_apply hg,fun z hz hf' hg' => ?_⟩
  have hn : ‖B‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact opNorm_le_bound _ (norm_nonneg x) (hB x)
  have hW : 0 ≤ weight l.length A (max r s) := by unfold weight; positivity
  refine (slab_bilinear_subword_estimate hT hA hr hs hU hV B f g l hf hg z hz hf' hg').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 3)) hU) hV) hW

private theorem profileOrderedWord_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set SpaceTime) (a : E) (v : SpaceTime) (l : List SpaceTime) :
    orderedDerivativeWithin S (v::l) (fun _ => a) = 0 := by
  induction l generalizing v with
  | nil => funext x; simp [orderedDerivativeWithin]
  | cons d l ih =>
    funext x
    change fderivWithin ℝ (orderedDerivativeWithin S (d::l) (fun _ => a)) S x v = 0
    rw [ih d]
    simp

set_option maxHeartbeats 12000000 in
theorem acousticProjection_closed_word_bound {T A r M δ : ℝ} (hT : 0 < T)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hM : 0 ≤ M) (hδ : 0 < δ)
    (b : SpaceTime → Space) (J : SpaceTime → SoundState →L[ℝ] SoundState) (l : List SpaceTime) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Cnorm := 3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*M*M
    let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*Cnorm
    let r' := (1+3*δ⁻¹*Q)*r
    let D := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*M
    ContDiffOn ℝ ∞ b S → ∀ z ∈ S, δ ≤ ‖b z‖^2 →
    J =ᶠ[𝓝[S] z] (fun u => profileAcousticPhaseProjection (b u)) →
    (∀ v : List SpaceTime, v.Sublist l → ‖orderedDerivativeWithin S v b z‖ ≤ M*weight v.length A r) →
    ‖orderedDerivativeWithin S l J z‖ ≤ (1+3*D*M)*weight l.length A r' := by
  intro S Cnorm Q r' D hb z hz hSize hNear hWord
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hQ : 0 ≤ Q := by dsimp only [Q,Cnorm]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hFactor : 1 ≤ (1+3*δ⁻¹*Q : ℝ) := le_add_of_nonneg_right (by positivity)
  have hR : r ≤ r' := le_mul_of_one_le_left hr hFactor
  have hr' : 0 ≤ r' := hr.trans hR
  let nb (u : SpaceTime) := ‖b u‖^2
  have hnb : ContDiffOn ℝ ∞ nb S := (contDiff_norm_sq ℝ).comp_contDiffOn hb
  obtain ⟨f,hf,hfNear⟩ := exists_profile_smooth_inv (pow_pos hδ 2)
  let dual (u : SpaceTime) := f (nb u) • b u
  have hDual : ContDiffOn ℝ ∞ dual S := (hf.comp_contDiffOn hnb).smul hb
  have hSize' : δ^2 ≤ (nb z)^2 := pow_le_pow_left₀ hδ.le hSize 2
  have he := (hnb.continuousOn z hz).eventually (hfNear (nb z) hSize')
  have hNearDual : dual =ᶠ[𝓝[S] z] (fun u => ((1:ℝ)*‖b u‖^2)⁻¹ • b u) := by
    filter_upwards [he] with u hu
    change f (nb u) • b u = ((1:ℝ)*‖b u‖^2)⁻¹ • b u
    rw [show f (nb u) = (nb u)⁻¹ from hu,one_mul]
  have hDualWord (v : List SpaceTime) (hv : v.Sublist l) :
      ‖orderedDerivativeWithin S v dual z‖ ≤ D*weight v.length A r' := by
    rw [(orderedDerivativeWithin_eventuallyEq hNearDual v).self_of_nhdsWithin hz]
    have hOne (s : List SpaceTime) (_ : s.Sublist v) :
        ‖orderedDerivativeWithin S s (fun _ => (1:ℝ)) z‖ ≤ 1*weight s.length A r := by
      cases s with
      | nil => simp [orderedDerivativeWithin,weight]
      | cons u s =>
        rw [profileOrderedWord_const,Pi.zero_apply,norm_zero]
        unfold weight
        positivity
    simpa only [D,r',Q,Cnorm,mul_one] using inverse_symbol_word_of_sound_and_normal hT hA hr zero_le_one hM hδ
      (fun _ => 1) b v contDiffOn_const hb z hz (by simpa only [abs_one,one_mul] using hSize)
      hOne (fun s hh => hWord s (hh.trans hv))
  let V (u : SpaceTime) := profileAcousticNormalBlock (dual u) (b u)
  let P := (inr ℝ Space ℝ).comp (snd ℝ Space ℝ)
  have hP : ‖P‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun w => by
    change ‖((0:Space),w.snd)‖ ≤ 1*‖w‖
    rw [one_mul]
    exact norm_prod_le_iff.mpr ⟨by simp,norm_snd_le w⟩
  obtain ⟨hV,hVBnd⟩ := unitBilinear_slab_word_bound hT hA hr' hr hD hM dual b
    profileAcousticNormalBlock profileAcousticNormalBlock_norm_le l hDual hb
  have hRel : (fun u => profileAcousticPhaseProjection (b u)) =ᶠ[𝓝[S] z] (fun u => V u+P) := by
    filter_upwards [hNearDual] with u hu
    have hu' : dual u = ((1:ℝ)*‖b u‖^2)⁻¹ • b u := hu
    apply ContinuousLinearMap.ext
    intro w
    change (phaseLongitudinal (b u) w.fst,w.snd) = (profileAcousticNormalBlock (dual u) (b u)) w+(0,w.snd)
    rw [profileAcousticNormalBlock_apply,hu',phaseLongitudinal_apply,Prod.mk_add_mk,add_zero,zero_add,
      real_inner_smul_left,one_mul,div_eq_mul_inv,mul_comm]
  have hCost := hVBnd z hz hDualWord hWord
  rw [max_eq_left hR] at hCost
  have hWeight (j : ℕ) : 0 ≤ weight j A r' := by unfold weight; positivity
  have hConst : ‖orderedDerivativeWithin S l (fun _ => P) z‖ ≤ weight l.length A r' := by
    cases l with
    | nil => simpa [orderedDerivativeWithin,weight] using hP
    | cons d l =>
      rw [profileOrderedWord_const,Pi.zero_apply,norm_zero]
      exact hWeight _
  rw [(orderedDerivativeWithin_eventuallyEq (hNear.trans hRel) l).self_of_nhdsWithin hz]
  change ‖orderedDerivativeWithin S l (V + fun _ => P) z‖ ≤ _
  rw [orderedDerivativeWithin_add_eq hs hV contDiffOn_const l hz]
  calc
    _ ≤ ‖orderedDerivativeWithin S l V z‖ + ‖orderedDerivativeWithin S l (fun _ => P) z‖ := norm_add_le _ _
    _ ≤ (3*D*M)*weight l.length A r'+weight l.length A r' := add_le_add hCost hConst
    _ = (1+3*D*M)*weight l.length A r' := by ring

end ChaplyginBlowup.Acoustic
