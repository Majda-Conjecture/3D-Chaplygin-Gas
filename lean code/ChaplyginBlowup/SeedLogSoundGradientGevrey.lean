import ChaplyginBlowup.SeedLogSoundGradientTime
import ChaplyginBlowup.SeedGevreyPositivePower
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! The same positive sound speed gives the log-gradient and its time
derivative. Both bounds preserve the two Mach factors of the actual
sound gradient and the positive time jet. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "Covector" => (Space →L[ℝ] ℝ)

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxSize 256 in
theorem exists_seedLogSoundGradient_machGevrey {L G H R P : ℝ}
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hH : 0 ≤ H) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {T t μ : ℝ} (hT : 0 < T),
      t ∈ Icc 0 T → 0 ≤ μ → μ ≤ 1 →
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let cₜ (c : SpaceTime → ℝ) (z : SpaceTime) := fderivWithin ℝ c S z (1,0)
      ∀ c : SpaceTime → ℝ, ContDiffOn ℝ ∞ c S → (∀ z ∈ S, c z ∈ Icc P⁻¹ P) →
      SpatialGevreySup (fun x => c (t,x)) L R →
      SpatialGevreySup (fderiv ℝ (fun x => c (t,x))) (G*μ^2) R →
      SpatialGevreySup (fun x => cₜ c (t,x)) (H*μ^2) R →
      ContDiffOn ℝ ∞ (seedLogSoundGradient c) S ∧
      SpatialGevreySup (fun x => seedLogSoundGradient c (t,x)) (C*μ^2) Q ∧
      SpatialGevreySup (fun x => fderivWithin ℝ (seedLogSoundGradient c) S (t,x) (1,0)) (C*μ^2) Q := by
  letI : NormedAddCommGroup Covector := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ Covector := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Covector →L[ℝ] Covector) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Covector →L[ℝ] Covector) := ContinuousLinearMap.toNormedSpace
  let M := lsmul ℝ ℝ (E := Covector)
  let Z := ‖M‖*P^3
  let R₀ := max (4*R) ((3*R)*(L*(3*P)+2))
  let C₀ := Z*G
  let C₁ := ‖M‖*H*C₀
  let C₂ := 12*R*H+C₁
  let C := 1+C₀+Z*C₂
  have hP' : 0 < P := zero_lt_one.trans_le hP
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hC₀ : 0 ≤ C₀ := mul_nonneg hZ hG
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hR₀ : 0 < R₀ := (show 0 < 4*R by positivity).trans_le (le_max_left _ _)
  refine ⟨C,8*R₀,by dsimp only [C]; positivity,by positivity,?_⟩
  intro T t μ hT ht hμ hμ₁ S cₜ c hc hRange hValue hGrad hTime
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hPos (z : SpaceTime) (hz : z ∈ S) : 0 < c z :=
    (inv_pos.mpr hP').trans_le (hRange z hz).1
  obtain ⟨hq,hqt⟩ := seedLogSoundGradient_time_rate hT hc (fun z hz => (hPos z hz).ne')
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (hf : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  let f := fun x : Space => c (t,x)
  let fₜ := fun x : Space => cₜ c (t,x)
  let q := fun x : Space => seedLogSoundGradient c (t,x)
  have hf : ContDiff ℝ ∞ f := hSlice hc
  have hfₜ : ContDiff ℝ ∞ fₜ := hSlice
    ((hc.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hq₀ : ContDiff ℝ ∞ q := hSlice hq
  have hInv : ContDiff ℝ ∞ (fun x => (f x)⁻¹) := hf.inv
    (fun x => (hPos (t,x) ⟨ht,mem_univ x⟩).ne')
  have hInvG₀ := spatialGevreySup_positivePower hf hP hL hR.le (p := -1) (by norm_num)
    (fun x => hRange (t,x) ⟨ht,mem_univ x⟩) hValue
  have hInvG : SpatialGevreySup (fun x => (f x)⁻¹) (P^3) R₀ := by
    rw [show (fun x => f x^(-1:ℝ)) = (fun x => (f x)⁻¹) from funext fun x => Real.rpow_neg_one _]
      at hInvG₀
    exact spatialGevreySup_mono (by positivity)
      (by positivity : 0 ≤ (3*R)*(L*(3*P)+2)) le_rfl (le_max_right _ _) hInvG₀
  have hRle : R ≤ R₀ := (show R ≤ 4*R by linarith only [hR.le]).trans (le_max_left _ _)
  have hGrad' := spatialGevreySup_mono (mul_nonneg hG (sq_nonneg μ)) hR.le le_rfl hRle hGrad
  have hQ₀' := SpatialGevreySup.bilinear M hInv (hf.fderiv_right (m := ∞) (by simp))
    (pow_nonneg hP'.le _) (mul_nonneg hG (sq_nonneg μ)) hR₀.le hInvG hGrad'
  have hQ₀ : SpatialGevreySup q (C₀*μ^2) (2*R₀) := by
    change SpatialGevreySup (fun x => M (f x)⁻¹ (fderiv ℝ f x)) _ _
    rw [show C₀*μ^2 = ‖M‖*P^3*(G*μ^2) by dsimp only [C₀,Z]; ring]
    exact hQ₀'
  have h2 : R₀ ≤ 2*R₀ := by linarith only [hR₀.le]
  have h4 : 2*R₀ ≤ 4*R₀ := by linarith only [hR₀.le]
  have h8 : 4*R₀ ≤ 8*R₀ := by linarith only [hR₀.le]
  have hTime' := spatialGevreySup_mono (mul_nonneg hH (sq_nonneg μ)) hR.le le_rfl (hRle.trans h2) hTime
  have hProd' := SpatialGevreySup.bilinear M hfₜ hq₀ (mul_nonneg hH (sq_nonneg μ))
    (mul_nonneg hC₀ (sq_nonneg μ)) (by positivity) hTime' hQ₀
  have hProd : SpatialGevreySup (fun x => fₜ x • q x) (C₁*μ^2) (4*R₀) := by
    have hμ₂ : μ^2 ≤ 1 := pow_le_one₀ hμ hμ₁
    have he : ‖M‖*(H*μ^2)*(C₀*μ^2) = (C₁*μ^2)*μ^2 := by dsimp only [C₁]; ring
    refine spatialGevreySup_mono (by positivity) (by positivity) ?_ (by linarith only [hR₀.le]) hProd'
    rw [he]
    exact mul_le_of_le_one_right (mul_nonneg hC₁ (sq_nonneg μ)) hμ₂
  have hGt := hTime.of_fderiv hfₜ (mul_nonneg hH (sq_nonneg μ)) hR.le
  have hGt' : SpatialGevreySup (fderiv ℝ fₜ) ((12*R*H)*μ^2) (4*R₀) := by
    rw [show (12*R*H)*μ^2 = 12*R*(H*μ^2) by ring]
    exact spatialGevreySup_mono (by positivity) (by positivity) le_rfl
      ((le_max_left _ _).trans (h2.trans h4 : R₀ ≤ 4*R₀)) hGt
  have hRateProduct : ContDiff ℝ ∞ (fun x => fₜ x • q x) := hfₜ.smul hq₀
  have hTimeJac : ContDiff ℝ ∞ (fderiv ℝ fₜ) := hfₜ.fderiv_right (m := ∞) (by simp)
  have hD : ContDiff ℝ ∞ (fun x => fderiv ℝ fₜ x-fₜ x • q x) := hTimeJac.sub hRateProduct
  have hDg : SpatialGevreySup (fun x => fderiv ℝ fₜ x-fₜ x • q x) (C₂*μ^2) (4*R₀) := by
    rw [show C₂*μ^2 = (12*R*H)*μ^2+C₁*μ^2 from add_mul _ _ _]
    exact hGt'.sub hTimeJac hRateProduct hProd
  have hTg := SpatialGevreySup.bilinear M hInv hD (pow_nonneg hP'.le _) (mul_nonneg hC₂ (sq_nonneg μ))
    (by positivity) (spatialGevreySup_mono (pow_nonneg hP'.le _) hR₀.le le_rfl (h2.trans h4) hInvG) hDg
  refine ⟨hq,spatialGevreySup_mono (by positivity) (by positivity) ?_ (h4.trans h8) hQ₀,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg μ)
    dsimp only [C]
    linarith only [mul_nonneg hZ hC₂]
  · have he : (fun x => fderivWithin ℝ (seedLogSoundGradient c) S (t,x) (1,0)) =
        fun x => M (f x)⁻¹ (fderiv ℝ fₜ x-fₜ x • q x) := funext fun x => hqt (t,x) ⟨ht,mem_univ x⟩
    rw [he]
    refine spatialGevreySup_mono (by positivity) (by positivity) ?_ (by linarith only [hR₀.le]) hTg
    calc
      _ = (Z*C₂)*μ^2 := by dsimp only [Z]; ring
      _ ≤ C*μ^2 := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₀]) (sq_nonneg μ)

end ChaplyginBlowup.Seed
