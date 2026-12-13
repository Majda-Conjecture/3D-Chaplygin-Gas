import ChaplyginBlowup.RayODE.Existence
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Quadratic Friedrichs approximations have a Banach-space solution on
the full chosen slab after cutting off outside the a priori norm ball. -/

noncomputable section

open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialClip (R : ℝ) (x : E) : E := (R/max R ‖x‖) • x

theorem radialClip_eq_self {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialClip R x = x := by
  rw [radialClip,max_eq_left hx,div_self hR.ne',one_smul]

theorem norm_radialClip_le {R : ℝ} (hR : 0 < R) (x : E) : ‖radialClip R x‖ ≤ R := by
  let a := max R ‖x‖
  have ha : 0 < a := hR.trans_le (le_max_left ..)
  change ‖(R/a) • x‖ ≤ R
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hR.le ha.le)]
  calc
    _ ≤ (R/a)*a := mul_le_mul_of_nonneg_left (le_max_right ..) (div_nonneg hR.le ha.le)
    _ = _ := div_mul_cancel₀ R ha.ne'

set_option maxHeartbeats 3600000 in
theorem radialClip_lipschitz {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (radialClip (E := E) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm,NNReal.coe_ofNat]
  wlog hxy : ‖y‖ ≤ ‖x‖ generalizing x y
  · simpa only [norm_sub_rev] using this y x (le_of_not_ge hxy)
  let a := max R ‖x‖
  let b := max R ‖y‖
  have ha : 0 < a := hR.trans_le (le_max_left ..)
  have hb : 0 < b := hR.trans_le (le_max_left ..)
  have hba : b ≤ a := max_le_max le_rfl hxy
  have h₁ : 0 ≤ R/a := div_nonneg hR.le ha.le
  have h₂ : R/a ≤ 1 := (div_le_one₀ ha).2 (le_max_left ..)
  have hab : a-b ≤ ‖x-y‖ := by
    have hd := norm_sub_norm_le x y
    have ht : ‖x‖ ≤ b + ‖x-y‖ := by
      have hy : ‖y‖ ≤ b := le_max_right .. 
      linarith only [hd,hy]
    have hMax : a ≤ b+‖x-y‖ :=
      max_le ((le_max_left R ‖y‖).trans (le_add_of_nonneg_right (norm_nonneg _))) ht
    linarith only [hMax]
  have he : radialClip R x-radialClip R y = (R/a) • (x-y)+(R/a-R/b) • y := by
    change (R/a) • x - (R/b) • y = _
    simp only [smul_sub,sub_smul]
    abel
  have hDiff : ‖R/a-R/b‖ = (R/a)*((a-b)/b) := by
    have hw := div_le_div_of_nonneg_left hR.le hb hba
    rw [Real.norm_of_nonpos (sub_nonpos.mpr hw)]
    field_simp <;> ring
  have hRatio : ((a-b)/b)*‖y‖ ≤ a-b := calc
    _ ≤ ((a-b)/b)*b :=
      mul_le_mul_of_nonneg_left (le_max_right ..) (div_nonneg (sub_nonneg.mpr hba) hb.le)
    _ = _ := div_mul_cancel₀ _ hb.ne'
  rw [he]
  calc
    _ ≤ ‖(R/a) • (x-y)‖ + ‖(R/a-R/b) • y‖ := norm_add_le _ _
    _ = (R/a)*‖x-y‖+(R/a)*(((a-b)/b)*‖y‖) := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg h₁,hDiff,mul_assoc]
    _ ≤ ‖x-y‖+‖x-y‖ := add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) h₂)
      ((mul_le_mul_of_nonneg_left (hRatio.trans hab) h₁).trans
        (mul_le_of_le_one_left (norm_nonneg _) h₂))
    _ = _ := by ring

def truncatedQuadraticField (R : ℝ) (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (x : E) : E :=
  A x+B (radialClip R x) (radialClip R x)

theorem truncatedQuadraticField_eq {R : ℝ} (hR : 0 < R)
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) {x : E} (hx : ‖x‖ ≤ R) :
    truncatedQuadraticField R A B x = A x+B x x := by
  rw [truncatedQuadraticField,radialClip_eq_self hR hx]

set_option maxHeartbeats 4600000 in
theorem truncatedQuadraticField_lipschitz {R : ℝ} (hR : 0 < R)
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) :
    ∃ K : ℝ≥0, LipschitzWith K (truncatedQuadraticField R A B) := by
  let K : ℝ≥0 := ⟨‖A‖+4*‖B‖*R,by positivity⟩
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let u := radialClip R x
  let v := radialClip R y
  have hL : ‖u-v‖ ≤ 2*‖x-y‖ := by
    simpa only [dist_eq_norm,NNReal.coe_ofNat] using (radialClip_lipschitz hR).dist_le_mul x y
  have hu : ‖u‖ ≤ R := norm_radialClip_le hR x
  have hv : ‖v‖ ≤ R := norm_radialClip_le hR y
  have hB (s t : E) : ‖B s t‖ ≤ ‖B‖*‖s‖*‖t‖ :=
    ((B s).le_opNorm t).trans (mul_le_mul_of_nonneg_right (B.le_opNorm s) (norm_nonneg _))
  have he : truncatedQuadraticField R A B x-truncatedQuadraticField R A B y =
      A (x-y)+(B (u-v) u+B v (u-v)) := by
    change (A x+B u u)-(A y+B v v) = _
    simp only [map_sub,sub_apply]
    abel
  rw [dist_eq_norm,dist_eq_norm,he]
  calc
    _ ≤ ‖A (x-y)‖+(‖B (u-v) u‖+‖B v (u-v)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖A‖*‖x-y‖ + (‖B‖*(2*‖x-y‖)*R+‖B‖*R*(2*‖x-y‖)) := by
      refine add_le_add (A.le_opNorm _) (add_le_add ((hB _ _).trans ?_) ((hB _ _).trans ?_))
      · gcongr
      · gcongr
    _ = _ := by
      change _ = (‖A‖+4*‖B‖*R)*‖x-y‖
      ring

theorem exists_truncatedQuadraticEvolution [CompleteSpace E] {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (u₀ : E) :
    ∃ u : ℝ → E, u 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u (truncatedQuadraticField R A B (u t)) t) ∧
      ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R → HasDerivAt u (A (u t)+B (u t) (u t)) t := by
  obtain ⟨K,hK⟩ := truncatedQuadraticField_lipschitz hR A B
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have hC : Continuous (Function.uncurry fun _ : ℝ => truncatedQuadraticField R A B) :=
    hK.continuous.comp continuous_snd
  obtain ⟨u,h₀,hu⟩ := EulerPacketExistence.exists_solution_on_compact_interval t₀ hC (fun _ => hK) u₀
  exact ⟨u,h₀,hu,fun t ht hn => (truncatedQuadraticField_eq hR A B hn) ▸ hu t ht⟩

end ChaplyginBlowup
