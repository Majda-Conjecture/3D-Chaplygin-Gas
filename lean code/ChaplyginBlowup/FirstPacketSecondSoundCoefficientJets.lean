import ChaplyginBlowup.SoundProfilePreparedTailBudget
import ChaplyginBlowup.AngleEstimate
import ChaplyginBlowup.ProfileAngularPrimitive

/-! The actual second sound coefficient and its spatial derivatives
are recovered by differentiating the same completed cylinder profile
twice in the fast angle at zero. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Angle Ray DerivativeWeight

private theorem spatial_jet_of_second_sound_angle {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (F : Space × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (mean b : Space → ℝ)
    (form : ∀ y θ, F (y,θ) = mean y+b y*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) θ) :
    ContDiff ℝ ∞ b ∧ ∀ (k : ℕ) (x : Space),
      ‖iteratedFDeriv ℝ k b x‖ ≤ ℓ*‖iteratedFDeriv ℝ (k+2) F (x,0)‖ := by
  let e : Space × ℝ := (0,1)
  let angle (p : Space × ℝ → ℝ) (w : Space × ℝ) := fderiv ℝ p w e
  have smooth (p : Space × ℝ → ℝ) (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (angle p) :=
    (hp.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ p)).clm_apply contDiff_const
  have read (p : Space × ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (y : Space) :
      deriv (fun θ : ℝ => p (y,θ)) = fun θ => angle p (y,θ) := by
    funext θ
    exact ((hp.differentiable (by simp) (y,θ)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ y).prodMk (hasDerivAt_id θ))).deriv
  let g := normalizedPrimitive (2*Real.pi) (Angle.profile ℓ)
  have dg : deriv g = Angle.profile ℓ := funext fun θ =>
    (normalizedPrimitive_hasDerivAt (2*Real.pi) (Angle.profile_smooth hℓ hℓ₁).continuous θ).deriv
  have g2 : iteratedDeriv 2 g 0 = ℓ⁻¹ := by
    rw [iteratedDeriv_succ',iteratedDeriv_one,dg,Angle.profile_slope_zero hℓ hℓ₁]
  let I := inl ℝ Space ℝ
  let L := ℓ • ContinuousLinearMap.id ℝ ℝ
  have recovery : b = L ∘ (angle (angle F) ∘ I) := by
    funext y
    have eq : (fun θ => F (y,θ)) = fun θ => mean y+b y*g θ := funext (form y)
    have coef := congrArg (fun p : ℝ → ℝ => iteratedDeriv 2 p 0) eq
    change iteratedDeriv 2 (fun θ => F (y,θ)) 0 = iteratedDeriv 2 (fun θ => mean y+b y*g θ) 0 at coef
    rw [iteratedDeriv_const_add (by decide : 0 < (2:ℕ)),iteratedDeriv_const_mul_field,g2,
      iteratedDeriv_succ',iteratedDeriv_one,read F hF y,read (angle F) (smooth F hF) y] at coef
    change b y = ℓ*angle (angle F) (y,0)
    change angle (angle F) (y,0) = b y*ℓ⁻¹ at coef
    rw [coef]
    field_simp [hℓ.ne']
  have two : ContDiff ℝ ∞ (angle (angle F)) := smooth _ (smooth F hF)
  have restricted : ContDiff ℝ ∞ (angle (angle F) ∘ I) := two.comp I.contDiff
  refine ⟨by rw [recovery]; exact L.contDiff.comp restricted,?_⟩
  intro k x
  have he : ‖e‖ = 1 := by simp [e,Prod.norm_def]
  have drop (p : Space × ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (j : ℕ) (w : Space × ℝ) :
      ‖iteratedFDeriv ℝ j (angle p) w‖ ≤ ‖iteratedFDeriv ℝ (j+1) p w‖ := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ p) := hp.fderiv_right (by simp)
    simpa only [angle,he,one_mul,norm_iteratedFDeriv_fderiv] using
      norm_iteratedFDeriv_clm_apply_const (x := w) (c := e) (n := j) hd.contDiffAt
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  have top : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have restrictNorm : ‖iteratedFDeriv ℝ k (angle (angle F) ∘ I) x‖ ≤
      ‖iteratedFDeriv ℝ k (angle (angle F)) (x,0)‖ := by
    rw [I.iteratedFDeriv_comp_right two x top]
    have h := (iteratedFDeriv ℝ k (angle (angle F)) (I x)).norm_compContinuousLinearMap_le (fun _ => I)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) ((pow_le_pow_left₀ (norm_nonneg I)
      (norm_inl_le_one ℝ Space ℝ) k).trans_eq (one_pow k)))
  have hL : ‖L‖ ≤ ℓ := by
    rw [show ‖L‖ = _ from norm_smul ℓ (ContinuousLinearMap.id ℝ ℝ),Real.norm_of_nonneg hℓ.le]
    exact mul_le_of_le_one_right hℓ.le norm_id_le
  rw [recovery]
  exact (L.norm_iteratedFDeriv_comp_left restricted.contDiffAt top).trans
    (mul_le_mul hL ((restrictNorm.trans (drop _ (smooth F hF) k (x,0))).trans (drop F hF (k+1) (x,0)))
      (norm_nonneg _) hℓ.le)

set_option maxHeartbeats 8500000 in
/-- The coefficient multiplying the normalized primitive in the second
sound oscillation uses only grade four of this completed finite prefix. -/
theorem ClosedSoundProfilePrefix.second_sound_coefficient_spatial_jets
    {T w R ℓ Peak : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp lead)
    (hT : 0 < T) (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (b : SpaceTime → ℝ)
    (second : ∀ (t : Icc (0:ℝ) T) x θ, (P.oscillation 2 ((t,x),θ)).snd =
      b (t,x)*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) θ) :
    let L := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let cost := P.meanCap 2 0+Peak*P.oscillationCap 2 0
    let cap := ‖L‖*(256*(cost*weight 4 P.A P.r))
    ∀ (t : Icc (0:ℝ) T),
      let b₀ (x : Space) := b (t,x)
      ContDiff ℝ ∞ b₀ ∧ ∀ x, |b₀ x| ≤ cap ∧ ‖gradient b₀ x‖ ≤ cap ∧
        ‖fderiv ℝ (gradient b₀) x‖ ≤ cap := by
  intro L cost cap t b₀
  let Q (z : SpaceTime × ℝ) := P.mean 2 z.1+P.oscillation 2 z
  let F (y : Space × ℝ) := (Q ((t,y.1),y.2)).snd
  have level := P.completedStateWords hT hAmp 2 (Finset.mem_Icc.mpr ⟨by decide,hN⟩)
  have hF : ContDiff ℝ ∞ F := by
    apply ContDiff.snd
    apply contDiffOn_univ.mp
    exact level.1.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun y _ => ⟨⟨t.property,mem_univ y.1⟩,mem_univ y.2⟩)
  have recovered := spatial_jet_of_second_sound_angle hℓ hℓ₁ F hF (fun x => (P.mean 2 (t,x)).snd) b₀
    (fun x θ => by change (P.mean 2 (t,x)).snd+(P.oscillation 2 ((t,x),θ)).snd = _; rw [second t x θ])
  have hc : 0 ≤ cost := add_nonneg (P.caps_nonneg 2 0).1 (mul_nonneg hPeak (P.caps_nonneg 2 0).2)
  have joint (m : ℕ) (hm : m ≤ 4) (x : Space) :
      ‖iteratedFDeriv ℝ m F (x,0)‖ ≤ ‖L‖*(4^m*(cost*weight m P.A P.r)) := by
    exact cylinderSoundSpatialJets_of_closedWords (R := R) hT Q 4 (fun n => cost*weight n P.A P.r)
      level.1 level.2.1 (fun u n _ => by
        have bounds := level.2.2.1 u 0 (by decide) n
        simpa only [inv_one,Nat.add_zero] using bounds.2.2) t (x,0) m hm
  have budget (k : ℕ) (hk : k ≤ 2) (x : Space) : ‖iteratedFDeriv ℝ k b₀ x‖ ≤ cap := by
    have hm : k+2 ≤ 4 := by omega
    have h₄ : (4:ℝ)^(k+2) ≤ 256 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hm).trans_eq (by norm_num)
    have wt := weight_mono_order P.exponent_nonneg P.radius_one_le hm
    have costWt : 0 ≤ cost*weight (k+2) P.A P.r := by
      unfold weight
      have := P.radius_one_le
      positivity
    exact ((recovered.2 k x).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ₁)).trans
      ((joint (k+2) hm x).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul h₄ (mul_le_mul_of_nonneg_left wt hc) costWt (by norm_num)) (norm_nonneg L)))
  refine ⟨recovered.1,?_⟩
  intro x
  have first := budget 1 (by decide) x
  rw [norm_iteratedFDeriv_one,← toDual_gradient,(toDual ℝ Space).norm_map] at first
  exact ⟨by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using budget 0 (by decide) x,
    first,(norm_fderiv_gradient_le_iteratedFDeriv b₀ recovered.1 x).trans (budget 2 le_rfl x)⟩

end ChaplyginBlowup.Acoustic
