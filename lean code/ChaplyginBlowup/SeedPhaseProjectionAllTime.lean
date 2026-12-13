import ChaplyginBlowup.SeedPositiveReciprocalAllTime
import ChaplyginBlowup.SeedGradedCoefficientProduct

/-! The longitudinal projection of the transported phase. A positive
time derivative gains the same Mach factor as the phase normal. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 3600000 in
theorem exists_phaseLongitudinal_time_grades (n : ℕ) {H R P : ℝ}
    (hH : 0 ≤ H) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {T ε : ℝ}, 0 < T → 0 ≤ ε → ε ≤ 1 →
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
      let e (j : ℕ) : ℕ := if j = 0 then 0 else 1
      ∀ (m : SpaceTime → Space), ContDiffOn ℝ ∞ m S → (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) →
      ContDiffOn ℝ ∞ (phaseLongitudinal ∘ m) S ∧ ∀ t : Icc (0:ℝ) T,
      (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) m (t,x)) (H*ε^(e j)) R) →
      ∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) (phaseLongitudinal ∘ m) (t,x))
        (C*ε^(e j)) Q := by
  letI : NormedAddCommGroup Op := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ Op := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Space →L[ℝ] Op) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space →L[ℝ] Op) := ContinuousLinearMap.toNormedSpace
  let dot := innerSL ℝ (E := Space)
  let tensor : Space →L[ℝ] Space →L[ℝ] Op := (smulRightL ℝ Space Space).comp dot
  let scale := lsmul ℝ ℝ (E := Op)
  let A := (2:ℝ)^n*‖dot‖*H^2
  let B := (2:ℝ)^n*‖tensor‖*H^2
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg dot)) (sq_nonneg H)
  have hB : 0 ≤ B := by
    exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg tensor)) (sq_nonneg H)
  have hr : 0 < 2*R := by positivity
  obtain ⟨Ci,Ri,hCi,hRi,inv⟩ := exists_positive_reciprocal_time_grades n hA hr hP
  let K := max Ci B
  let q := max Ri (2*R)
  let K' := (2:ℝ)^n*‖scale‖*K^2
  have hk : 0 ≤ K := hCi.le.trans (le_max_left _ _)
  have hq : 0 < q := hRi.trans_le (le_max_left _ _)
  have hk' : 0 ≤ K' := by
    exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg scale)) (sq_nonneg K)
  refine ⟨1+K',2*q,by positivity,by positivity,?_⟩
  intro T ε hT hε hu S d e m hm range
  let s (z : SpaceTime) := dot (m z) (m z)
  let v (z : SpaceTime) := tensor (m z) (m z)
  have seq (z) : s z = ‖m z‖^2 := by
    simp only [s,dot,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  have sr (z) (hz : z ∈ S) : s z ∈ Icc P⁻¹ P := by rw [seq]; exact range z hz
  have hs : ContDiffOn ℝ ∞ s S := (dot.contDiff.comp_contDiffOn hm).clm_apply hm
  have hv : ContDiffOn ℝ ∞ v S := (tensor.contDiff.comp_contDiffOn hm).clm_apply hm
  have hi := hs.inv (fun z hz => ((inv_pos.mpr (zero_lt_one.trans_le hP)).trans_le (sr z hz).1).ne')
  have rep : phaseLongitudinal ∘ m = fun z => scale (s z)⁻¹ (v z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro y
    change phaseLongitudinal (m z) y = (s z)⁻¹ • (⟪m z,y⟫_ℝ • m z)
    rw [seq,phaseLongitudinal] <;> rfl
  rw [rep]
  refine ⟨(scale.contDiff.comp_contDiffOn hi).clm_apply hv,?_⟩
  intro t raw
  have ds := coefficient_product_time_grades dot hT hH hR.le hε hu n t m m hm hm raw raw
  have dv := coefficient_product_time_grades tensor hT hH hR.le hε hu n t m m hm hm raw raw
  have di := inv hT hε hu s hs sr t ds
  have result := coefficient_product_time_grades scale hT hk hq.le hε hu n t (fun z => (s z)⁻¹) v hi hv
    (fun j hj => spatialGevreySup_mono (mul_nonneg hCi.le (pow_nonneg hε _)) hRi.le
      (mul_le_mul_of_nonneg_right (le_max_left Ci B) (pow_nonneg hε _)) (le_max_left _ _) (di j hj))
    (fun j hj => spatialGevreySup_mono (mul_nonneg hB (pow_nonneg hε _)) hr.le
      (mul_le_mul_of_nonneg_right (le_max_right Ci B) (pow_nonneg hε _)) (le_max_right _ _) (dv j hj))
  exact fun j hj => spatialGevreySup_mono (mul_nonneg hk' (pow_nonneg hε _)) (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hε _)) le_rfl (result j hj)

end ChaplyginBlowup.Seed
