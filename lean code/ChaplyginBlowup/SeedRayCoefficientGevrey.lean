import ChaplyginBlowup.ProjectedSoundProfiles
import ChaplyginBlowup.SeedGevreyPositivePower
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! The actual ray projection has bounded Gevrey derivatives on any
fixed annulus for the normal. The coefficient in the amplitude equation
therefore retains the small factor carried by the velocity Jacobian. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "Op" => (Space →L[ℝ] Space)

def rayAmplitudeCoefficient (J : Op) (m : Space) : Op :=
  (2:ℝ) • (phaseLongitudinal m).comp J-J

theorem rayAmplitudeCoefficient_apply (J : Op) (m a : Space) :
    rayAmplitudeCoefficient J m a = Ray.amplitudeRhs J m a := by
  rw [rayAmplitudeCoefficient,sub_apply,smul_apply,comp_apply,phaseLongitudinal_apply,
    smul_smul,Ray.amplitudeRhs,← mul_div_assoc]
  abel

set_option maxHeartbeats 12500000 in
set_option synthInstance.maxSize 256 in
theorem exists_seedPhaseLongitudinal_spatialGevrey {A R P : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C Q : ℝ, 0 ≤ C ∧ 0 < Q ∧ ∀ {m : Space → Space},
      ContDiff ℝ ∞ m → SpatialGevreySup m A R →
      (∀ x, ‖m x‖^2 ∈ Icc P⁻¹ P) → SpatialGevreySup (phaseLongitudinal ∘ m) C Q := by
  letI : NormedAddCommGroup Op := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ Op := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space →L[ℝ] Op) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space →L[ℝ] Op) := ContinuousLinearMap.toNormedSpace
  let I := innerSL ℝ (E := Space)
  let B : Space →L[ℝ] Space →L[ℝ] Op := (smulRightL ℝ Space Space).comp I
  let S := lsmul ℝ ℝ (E := Op)
  let C₀ := ‖I‖*A*A
  let C₁ := ‖B‖*A*A
  let Q₀ := (3*(2*R))*(C₀*(3*P)+2)
  let Q := max (2*R) Q₀
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (norm_nonneg B) hA) hA
  have hQ₀ : 0 < Q₀ := by dsimp only [Q₀]; positivity
  have hQ : 0 < Q := hQ₀.trans_le (le_max_right _ _)
  refine ⟨‖S‖*P^3*C₁,2*Q,by positivity,by positivity,?_⟩
  intro m hm hM hRange
  let q (x : Space) := ⟪m x,m x⟫_ℝ
  have hq_eq (x : Space) : q x = ‖m x‖^2 := real_inner_self_eq_norm_sq _
  have hq : ContDiff ℝ ∞ q := hm.inner ℝ hm
  have hqP (x : Space) : q x ∈ Icc P⁻¹ P := by rw [hq_eq]; exact hRange x
  have hqG : SpatialGevreySup q C₀ (2*R) := SpatialGevreySup.bilinear I hm hm hA hA hR.le hM hM
  have hInv := spatialGevreySup_positivePower hq hP hC₀ (by positivity : 0 ≤ 2*R)
    (p := -1) (by norm_num) hqP hqG
  have hInvG : SpatialGevreySup (fun x => (q x)⁻¹) (P^3) Q := by
    apply spatialGevreySup_mono (pow_nonneg hP₀ _) hQ₀.le le_rfl (le_max_right _ _)
    simpa only [Real.rpow_neg_one,Q₀] using hInv
  have hInvS : ContDiff ℝ ∞ (fun x => (q x)⁻¹) :=
    hq.inv (fun x => (lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans_le hP)) (hqP x).1).ne')
  have hBG : SpatialGevreySup (fun x => B (m x) (m x)) C₁ Q := by
    have h := SpatialGevreySup.bilinear B hm hm hA hA hR.le hM hM
    have hb : SpatialGevreySup (fun x => B (m x) (m x)) C₁ (2*R) := h
    exact spatialGevreySup_mono hC₁ (mul_nonneg (by norm_num) hR.le)
      le_rfl (le_max_left _ _) hb
  have hBm : ContDiff ℝ ∞ (B ∘ m) := B.contDiff.comp hm
  have hBS : ContDiff ℝ ∞ (fun x => B (m x) (m x)) := hBm.clm_apply hm
  have h := SpatialGevreySup.bilinear S hInvS hBS (pow_nonneg hP₀ _) hC₁ hQ.le hInvG hBG
  have he : (fun x => S ((q x)⁻¹) (B (m x) (m x))) = phaseLongitudinal ∘ m := by
    funext x
    apply ContinuousLinearMap.ext
    intro y
    change (q x)⁻¹ • (⟪m x,y⟫_ℝ • m x) = (phaseLongitudinal (m x)) y
    rw [hq_eq,phaseLongitudinal] <;> rfl
  rw [he] at h
  exact h

set_option maxHeartbeats 10500000 in
set_option synthInstance.maxSize 256 in
theorem exists_seedRayAmplitudeCoefficient_spatialGevrey {A R P : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {m : Space → Space} {J : Space → Op} {δ : ℝ},
      0 ≤ δ → ContDiff ℝ ∞ m → ContDiff ℝ ∞ J →
      SpatialGevreySup m A R → SpatialGevreySup J δ R →
      (∀ x, ‖m x‖^2 ∈ Icc P⁻¹ P) →
      SpatialGevreySup (fun x => rayAmplitudeCoefficient (J x) (m x)) (C*δ) Q := by
  obtain ⟨C₀,Q₀,hC₀,hQ₀,hProj⟩ := exists_seedPhaseLongitudinal_spatialGevrey hA hR hP
  let D := compL ℝ Space Space Space
  let L := (2:ℝ) • ContinuousLinearMap.id ℝ Op
  let Q := max R Q₀
  let C := ‖L‖*(‖D‖*C₀)+1
  have hQ : 0 < Q := hR.trans_le (le_max_left _ _)
  refine ⟨C,2*Q,by dsimp only [C]; positivity,by positivity,?_⟩
  intro m J δ hδ hm hJ hM hJG hRange
  have hms (x : Space) : m x ≠ 0 := by
    intro he
    have h := (hRange x).1
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (not_le_of_gt (inv_pos.mpr (zero_lt_one.trans_le hP))) h
  have hProjS : ContDiff ℝ ∞ (phaseLongitudinal ∘ m) := by
    have hInv : ContDiff ℝ ∞ (fun x => (‖m x‖^2)⁻¹) := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact (hm.inner ℝ hm).inv (fun x => by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hms x)))
    have hSpan := (toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).contDiff.comp hm
    have hInner := (innerSL ℝ (E := Space)).contDiff.comp hm
    exact hInv.smul (hSpan.clm_comp hInner)
  have hA₀ := spatialGevreySup_mono hC₀ hQ₀.le le_rfl (le_max_right R Q₀)
    (hProj hm hM hRange)
  have hB₀ := spatialGevreySup_mono hδ hR.le le_rfl (le_max_left R Q₀) hJG
  have hC₁ := SpatialGevreySup.bilinear D hProjS hJ hC₀ hδ hQ.le hA₀ hB₀
  have hC₁s : ContDiff ℝ ∞ (fun x => D (phaseLongitudinal (m x)) (J x)) := hProjS.clm_comp hJ
  have hC₁G := hC₁.postcomp hC₁s L
  have hC₁S := L.contDiff.comp hC₁s
  have hJ' := spatialGevreySup_mono hδ hR.le le_rfl (show R ≤ 2*Q by
    exact (le_max_left R Q₀).trans (by linarith [hQ.le])) hJG
  have hF := hC₁G.sub hC₁S hJ hJ'
  have hPow : ‖L‖*(‖D‖*C₀*δ)+δ = C*δ := by dsimp only [C]; ring
  rw [hPow] at hF
  exact hF

end ChaplyginBlowup.Seed
