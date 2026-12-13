import ChaplyginBlowup.ManuscriptNewtonTrialRadialEnvelope
import ChaplyginBlowup.SoundBackgroundOffShellResidual

/-! The radial margin uses the actual mass residual of the prepared field.
The fast velocity derivative contributes only with its numerical coefficient. -/

noncomputable section

open ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

private theorem norm_fderiv_slice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} {z : SpaceTime} (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun y => f (z.1,y)) z.2‖ ≤ ‖fderiv ℝ f z‖ := by
  rw [show fderiv ℝ (fun y => f (z.1,y)) z.2 = (fderiv ℝ f z).comp (inr ℝ ℝ Space) from
    (hf.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one ℝ ℝ Space))

set_option maxHeartbeats 8500000 in
theorem newtonFirstOrderCoefficients_add_sub_le_of_massResidual
    {c s : SpaceTime → ℝ} {v u : SpaceTime → Space} {z : SpaceTime} {Ds Dv Dγ : ℝ}
    (hc : DifferentiableAt ℝ c z) (hs : DifferentiableAt ℝ s z)
    (hv : DifferentiableAt ℝ v z) (hu : DifferentiableAt ℝ u z)
    (hDs : ‖fderiv ℝ s z‖ ≤ Ds) (hDv : ‖fderiv ℝ u z‖ ≤ Dv)
    (hγ : |relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+u) z-
      relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ Dγ) :
    ‖newtonFirstOrderCoefficients (c+s) (v+u) z-newtonFirstOrderCoefficients c v z‖ ≤
      Ds+2*Dv+Dγ := by
  have hDs₀ := (norm_nonneg _).trans hDs
  have hDv₀ := (norm_nonneg _).trans hDv
  have hγ₀ := (abs_nonneg _).trans hγ
  have hDt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : SpaceTime →L[ℝ] E) :
      ‖F (1,0)‖ ≤ ‖F‖ := by simpa using F.le_opNorm (1,0)
  have hNormAdd {E : Type} [NormedAddCommGroup E] (x y : E) :
      |‖x+y‖-‖x‖| ≤ ‖y‖ := by simpa using abs_norm_sub_norm_le (x+y) x
  let P := newtonFirstOrderCoefficients (c+s) (v+u) z-newtonFirstOrderCoefficients c v z
  have h₀ : |P 0| ≤ Ds := by
    change abs (abs (timePartial (c+s) z)-abs (timePartial c z)) ≤ Ds
    have he : timePartial (c+s) z = timePartial c z+timePartial s z := by
      unfold timePartial
      rw [(hc.hasFDerivAt.add hs.hasFDerivAt).fderiv,add_apply]
    rw [he,← Real.norm_eq_abs (timePartial c z+timePartial s z),← Real.norm_eq_abs (timePartial c z)]
    have hTime : ‖timePartial s z‖ ≤ Ds := (hDt (fderiv ℝ s z)).trans hDs
    exact (hNormAdd (timePartial c z) (timePartial s z)).trans hTime
  have h₁ : |P 1| ≤ Dv := by
    change |‖fderiv ℝ (v+u) z (1,0)‖-‖fderiv ℝ v z (1,0)‖| ≤ Dv
    rw [(hv.hasFDerivAt.add hu.hasFDerivAt).fderiv,add_apply]
    have hTime : ‖fderiv ℝ u z (1,0)‖ ≤ Dv := (hDt (fderiv ℝ u z)).trans hDv
    exact (hNormAdd (fderiv ℝ v z (1,0)) (fderiv ℝ u z (1,0))).trans hTime
  have hSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f g : SpaceTime → E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
      |‖fderiv ℝ (fun y => (f+g) (z.1,y)) z.2‖-‖fderiv ℝ (fun y => f (z.1,y)) z.2‖| ≤
        ‖fderiv ℝ g z‖ := by
    let F (x : Space) := f (z.1,x)
    let G (x : Space) := g (z.1,x)
    have hLift : DifferentiableAt ℝ (fun x : Space => (z.1,x)) z.2 :=
      (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
    have hf' : DifferentiableAt ℝ F z.2 := hf.comp z.2 hLift
    have hg' : DifferentiableAt ℝ G z.2 := hg.comp z.2 hLift
    change |‖fderiv ℝ (F+G) z.2‖-‖fderiv ℝ F z.2‖| ≤ _
    rw [fderiv_add hf' hg']
    have hG : ‖fderiv ℝ G z.2‖ ≤ ‖fderiv ℝ g z‖ := norm_fderiv_slice_le hg
    exact (hNormAdd (fderiv ℝ F z.2) (fderiv ℝ G z.2)).trans hG
  have h₂ : |P 2| ≤ Ds := by
    change |‖fderiv ℝ (fun y => (c+s) (z.1,y)) z.2‖-‖fderiv ℝ (fun y => c (z.1,y)) z.2‖| ≤ Ds
    exact (hSpace hc hs).trans hDs
  have h₃ : |P 3| ≤ Dv := by
    change |‖fderiv ℝ (fun y => (v+u) (z.1,y)) z.2‖-‖fderiv ℝ (fun y => v (z.1,y)) z.2‖| ≤ Dv
    exact (hSpace hv hu).trans hDv
  have h₄ : |P 4| ≤ Dγ := by
    change abs (abs (relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+u) z)-
      abs (relativeMassResidual (fun y => (c y)⁻¹) v z)) ≤ Dγ
    have h := abs_norm_sub_norm_le
      (relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+u) z)
      (relativeMassResidual (fun y => (c y)⁻¹) v z)
    exact (by simpa only [Real.norm_eq_abs] using h.trans (by simpa only [Real.norm_eq_abs] using hγ))
  have h₅ : |P 5| ≤ 2*Dv+Dγ := by
    have he : P 5 = 2*P 3+P 4 := by simp [P,newtonFirstOrderCoefficients]; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg zero_le_two]
    exact add_le_add (mul_le_mul_of_nonneg_left h₃ zero_le_two) h₄
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ Ds+2*Dv+Dγ by positivity)).mpr
  intro i
  change ‖P i‖ ≤ _
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact h₀.trans (by linarith only [hDv₀,hγ₀])
  · exact h₁.trans (by linarith only [hDs₀,hDv₀,hγ₀])
  · exact h₂.trans (by linarith only [hDv₀,hγ₀])
  · exact h₃.trans (by linarith only [hDs₀,hDv₀,hγ₀])
  · exact h₄.trans (by linarith only [hDs₀,hDv₀])
  · exact h₅.trans (by linarith only [hDs₀])

theorem abs_relativeMassResidual_le_of_normalized_soundResidual
    {d freq M : ℝ} {N : ℕ} {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime} {q : Space × ℝ}
    (hd : 0 < d) (hc : d ≤ c z) (hf : 0 < freq)
    (hRes : soundResidual v c z = (freq⁻¹)^N • q) (hM : |q.2| ≤ M) :
    |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ (freq⁻¹)^N*(M/d) := by
  have hc₀ := hd.trans_le hc
  have hPow := pow_nonneg (inv_nonneg.mpr hf.le) N
  rw [relativeMassResidual_inv_sound_eq_neg_soundResidual_div hc₀.ne',hRes]
  change |(-((freq⁻¹)^N*q.2))/c z| ≤ _
  rw [abs_div,abs_neg,abs_mul,abs_of_nonneg hc₀.le,abs_of_nonneg hPow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hM hc₀.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hM) hd hc)) hPow

end ChaplyginBlowup.Acoustic
