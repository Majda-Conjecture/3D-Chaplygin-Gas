import ChaplyginBlowup.PreparedSoundTrialRange
import ChaplyginBlowup.ManuscriptNewtonTrialGeometryErrors
import ChaplyginBlowup.ManuscriptNewtonCurvatureAbsoluteBound

/-! The strict state bounds and the low absolute coefficients hold for
the same physical trial as the signed curvature calculation. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

theorem manuscriptNewtonTrial_closedState_of_weighted_caps
    {c₀ s : SpaceTime → ℝ} {v₀ w : SpaceTime → Space} {z : SpaceTime}
    {a R d D ν K δ e : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hD : 0 ≤ D) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδe : δ ≤ e)
    (hc₀ : ContDiff ℝ 2 c₀) (hs : ContDiff ℝ 2 s)
    (hv₀ : ContDiff ℝ 2 v₀) (hw : ContDiff ℝ 2 w) :
    let χ := conjugatingWeight a R z.2
    let c := c₀+s
    let v := v₀+w
    let γ₀ := relativeMassResidual (fun y => (c₀ y)⁻¹) v₀
    let γ := relativeMassResidual (fun y => (c y)⁻¹) v
    let H := 3+(1+D+K)/d+K*(1+D)/d^2
    let A := K+(H+1)*δ
    d+e ≤ c₀ z → c₀ z ≤ D-e → ‖v₀ z‖+(1+ν)*e ≤ ν*c₀ z →
    ‖fderiv ℝ c₀ z‖ ≤ K → ‖fderiv ℝ v₀ z‖ ≤ K →
    ‖fderiv ℝ (velocityJacobian v₀) z‖ ≤ K → |γ₀ z| ≤ K →
    χ*|s z| ≤ δ → χ*‖w z‖ ≤ δ → χ*‖fderiv ℝ s z‖ ≤ δ →
    χ*‖fderiv ℝ w z‖ ≤ δ → χ*‖fderiv ℝ (velocityJacobian w) z‖ ≤ δ →
    (d ≤ c z ∧ c z ≤ D ∧ ‖v z‖ ≤ ν*c z) ∧
      ‖v z‖ ≤ D ∧ ‖fderiv ℝ c z‖ ≤ A ∧ ‖fderiv ℝ v z‖ ≤ A ∧
      ‖velocityJacobian v z‖ ≤ A ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ A ∧
      |γ z| ≤ A ∧ ‖jacobiCurvature (fun y => (c y)⁻¹) v z‖ ≤ 2*A^2+A*(1+D) := by
  intro χ c v γ₀ γ H A hLo hHi hSub hDc₀ hDv₀ hDJ₀ hγ₀ hS hW hDs hDw hDJ
  have he : 0 ≤ e := hδ.trans hδe
  have hχ : 1 ≤ χ := by
    dsimp only [χ,conjugatingWeight]
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hS₀ : |s z| ≤ δ := (le_mul_of_one_le_left (abs_nonneg _) hχ).trans hS
  have hW₀ : ‖w z‖ ≤ δ := (le_mul_of_one_le_left (norm_nonneg _) hχ).trans hW
  have hDs₀ : ‖fderiv ℝ s z‖ ≤ δ :=
    (le_mul_of_one_le_left (norm_nonneg (fderiv ℝ s z)) hχ).trans hDs
  have hDw₀ : ‖fderiv ℝ w z‖ ≤ δ :=
    (le_mul_of_one_le_left (norm_nonneg (fderiv ℝ w z)) hχ).trans hDw
  have hDJw : ‖fderiv ℝ (velocityJacobian w) z‖ ≤ δ :=
    (le_mul_of_one_le_left (norm_nonneg (fderiv ℝ (velocityJacobian w) z)) hχ).trans hDJ
  have hRange := preparedSoundTrial_range_of_error hν hLo hHi hSub (hS₀.trans hδe) (hW₀.trans hδe)
  have hLo₀ : d ≤ c₀ z := (le_add_of_nonneg_right he).trans hLo
  have hHi₀ : c₀ z ≤ D := hHi.trans (sub_le_self _ he)
  have hV₀ : ‖v₀ z‖ ≤ D := by
    have hm : ν*c₀ z ≤ D :=
      (mul_le_of_le_one_left (hd.le.trans hLo₀) hν₁).trans hHi₀
    exact (le_add_of_nonneg_right (by positivity)).trans (hSub.trans hm)
  have hV : ‖v z‖ ≤ D :=
    hRange.2.2.trans ((mul_le_of_le_one_left (hd.le.trans hRange.1) hν₁).trans hRange.2.1)
  have hdC := hc₀.differentiable (by norm_num) z
  have hdS := hs.differentiable (by norm_num) z
  have hdV := hv₀.differentiable (by norm_num) z
  have hdW := hw.differentiable (by norm_num) z
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hKA : K+δ ≤ A := by
    change K+δ ≤ K+(H+1)*δ
    nlinarith only [mul_nonneg hH hδ]
  have hDc : ‖fderiv ℝ c z‖ ≤ A := by
    change ‖fderiv ℝ (c₀+s) z‖ ≤ A
    rw [fderiv_add hdC hdS]
    exact (norm_add_le _ _).trans ((add_le_add hDc₀ hDs₀).trans hKA)
  have hDv : ‖fderiv ℝ v z‖ ≤ A := by
    change ‖fderiv ℝ (v₀+w) z‖ ≤ A
    rw [fderiv_add hdV hdW]
    exact (norm_add_le _ _).trans ((add_le_add hDv₀ hDw₀).trans hKA)
  have hSpatial {u : SpaceTime → Space} {B : ℝ} (hU : DifferentiableAt ℝ u z)
      (hB : ‖fderiv ℝ u z‖ ≤ B) : ‖velocityJacobian u z‖ ≤ B := by
    apply opNorm_le_bound _ ((norm_nonneg (fderiv ℝ u z)).trans hB)
    intro p
    rw [velocityJacobian_apply hU]
    exact ((fderiv ℝ u z).le_opNorm (0,p)).trans (by
      simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg p)] using
        mul_le_mul_of_nonneg_right hB (norm_nonneg ((0,p) : SpaceTime)))
  have hJ₀ := hSpatial hdV hDv₀
  have hJ := hSpatial (hdV.add hdW) hDv
  have hJAdd : velocityJacobian v = velocityJacobian v₀+velocityJacobian w := by
    funext y
    have hV' := hv₀.differentiable (by norm_num) y
    have hW' := hw.differentiable (by norm_num) y
    apply ContinuousLinearMap.ext
    intro p
    rw [velocityJacobian_apply (hV'.add hW')]
    change _ = velocityJacobian v₀ y p+velocityJacobian w y p
    rw [velocityJacobian_apply hV',velocityJacobian_apply hW']
    unfold directional
    rw [fderiv_add hV' hW',add_apply]
  have hSmooth₀ : ContDiff ℝ 1 (velocityJacobian v₀) :=
    contDiffOn_univ.mp (velocityJacobian_contDiffOn_one_of_two isOpen_univ hv₀.contDiffOn)
  have hSmoothW : ContDiff ℝ 1 (velocityJacobian w) :=
    contDiffOn_univ.mp (velocityJacobian_contDiffOn_one_of_two isOpen_univ hw.contDiffOn)
  have hDJv : ‖fderiv ℝ (velocityJacobian v) z‖ ≤ A := by
    rw [hJAdd,fderiv_add (hSmooth₀.differentiable one_ne_zero z) (hSmoothW.differentiable one_ne_zero z)]
    exact (norm_add_le (fderiv ℝ (velocityJacobian v₀) z) (fderiv ℝ (velocityJacobian w) z)).trans
      ((add_le_add hDJ₀ hDJw).trans hKA)
  have hγDiff := (@manuscriptNewtonTrial_geometry_errors_of_weighted_caps c₀ s v₀ w z a R d D K δ
    ha hd hδ hδ₁ hc₀ hs hv₀ hw hLo₀ hRange.1 hV₀ hV hDc₀ hJ₀ hDJ₀ hγ₀ hS hW hDs hDw hDJ).1
  have hγAbs : |γ z| ≤ A := by
    calc
      _ = |(γ z-γ₀ z)+γ₀ z| := congrArg abs (sub_add_cancel _ _).symm
      _ ≤ |γ z-γ₀ z|+|γ₀ z| := abs_add_le ..
      _ ≤ H*δ+K := add_le_add hγDiff hγ₀
      _ ≤ A := by
        change H*δ+K ≤ K+(H+1)*δ
        nlinarith only [hδ]
  have hQ := norm_jacobiCurvature_invSound_le_of_derivative_caps (hc₀.add hs) (hv₀.add hw)
    (hd.trans_le hRange.1).ne' hV hJ hDJv hγAbs
  exact ⟨hRange,hV,hDc,hDv,hJ,hDJv,hγAbs,hQ⟩

end ChaplyginBlowup.Acoustic
