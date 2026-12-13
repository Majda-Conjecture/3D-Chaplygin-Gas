import ChaplyginBlowup.Equation
import ChaplyginBlowup.GevreyCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The literal radial and angular functions in the locked supplement. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.ManuscriptPacketCutoff

def flatDenominator (s : ℝ) : ℝ := expNegInvGlue (1-s)+expNegInvGlue s

def radialTransition (s : ℝ) : ℝ := expNegInvGlue (1-s)/flatDenominator s

def spatialCutoff (x : Space) : ℝ :=
  radialTransition ((‖x‖^2-((1:ℝ)/4)^2)/(((3:ℝ)/8)^2-((1:ℝ)/4)^2))

def scaledSpatialCutoff (ℓ : ℝ) (x : Space) : ℝ := spatialCutoff (ℓ⁻¹ • x)

def angularBump (z : ℝ) : ℝ := Real.exp 1*expNegInvGlue (1-4*z^2)

theorem flatDenominator_lower (s : ℝ) : Real.exp (-2) ≤ flatDenominator s := by
  have hAtHalf : expNegInvGlue (1/2:ℝ) = Real.exp (-2) := by
    norm_num [expNegInvGlue]
  rw [← hAtHalf]
  change expNegInvGlue (1/2:ℝ) ≤ expNegInvGlue (1-s)+expNegInvGlue s
  by_cases hs : (1/2:ℝ) ≤ s
  · exact (expNegInvGlue.monotone hs).trans (le_add_of_nonneg_left (expNegInvGlue.nonneg _))
  · have h : (1/2:ℝ) ≤ 1-s := by linarith only [lt_of_not_ge hs]
    exact (expNegInvGlue.monotone h).trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _))

theorem radialTransition_contDiff : ContDiff ℝ ∞ radialTransition := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => expNegInvGlue (1-s)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  exact h.div (h.add expNegInvGlue.contDiff) (fun s => ((Real.exp_pos _).trans_le (flatDenominator_lower s)).ne')

theorem radialTransition_mem_Icc (s : ℝ) : radialTransition s ∈ Icc (0:ℝ) 1 := by
  have hp := (Real.exp_pos _).trans_le (flatDenominator_lower s)
  refine ⟨div_nonneg (expNegInvGlue.nonneg _) hp.le,(div_le_one hp).mpr ?_⟩
  exact le_add_of_nonneg_right (expNegInvGlue.nonneg s)

theorem radialTransition_one {s : ℝ} (hs : s ≤ 0) : radialTransition s = 1 := by
  unfold radialTransition flatDenominator
  rw [expNegInvGlue.zero_of_nonpos hs,add_zero]
  exact div_self (expNegInvGlue.pos_of_pos (by linarith only [hs])).ne'

theorem radialTransition_zero {s : ℝ} (hs : 1 ≤ s) : radialTransition s = 0 := by
  unfold radialTransition
  rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs),zero_div]

theorem spatialCutoff_properties :
    ContDiff ℝ ∞ spatialCutoff ∧ Function.Even spatialCutoff ∧
    (∀ x, spatialCutoff x ∈ Icc (0:ℝ) 1) ∧
    (∀ x : Space, ‖x‖ ≤ 1/4 → spatialCutoff x = 1) ∧
    tsupport spatialCutoff ⊆ Metric.closedBall (0:Space) (3/8) := by
  have hDen : (0:ℝ) < (3/8)^2-(1/4)^2 := by norm_num
  refine ⟨radialTransition_contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _),
    fun x => by simp [spatialCutoff,norm_neg],fun _ => radialTransition_mem_Icc _,?_,?_⟩
  · intro x hx
    apply radialTransition_one
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)) hDen.le
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have h : spatialCutoff x ≠ 0 := hx
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    by_contra! hr
    apply h
    apply radialTransition_zero
    apply (le_div_iff₀ hDen).mpr
    have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/8) hr.le 2
    linarith only [hSq]

theorem scaledSpatialCutoff_properties {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (scaledSpatialCutoff ℓ) ∧ Function.Even (scaledSpatialCutoff ℓ) ∧
    (∀ x : Space, ‖x‖ ≤ ℓ/4 → scaledSpatialCutoff ℓ x = 1) ∧
    tsupport (scaledSpatialCutoff ℓ) ⊆ Metric.closedBall (0:Space) (3*ℓ/8) := by
  rcases spatialCutoff_properties with ⟨hχ,hEven,_,hOne,hSupp⟩
  have hScale : ContDiff ℝ ∞ (fun x : Space => ℓ⁻¹ • x) := contDiff_id.const_smul _
  refine ⟨hχ.comp hScale,fun x => by
    simpa only [scaledSpatialCutoff,smul_neg] using hEven (ℓ⁻¹ • x),?_,?_⟩
  · intro x hx
    apply hOne
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le),← div_eq_inv_mul]
    exact (div_le_iff₀ hℓ).mpr (by linarith only [hx])
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have h := Metric.mem_closedBall.mp (hSupp (subset_tsupport _ (show spatialCutoff (ℓ⁻¹ • x) ≠ 0 from hx)))
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le),← div_eq_inv_mul] at h
    rw [Metric.mem_closedBall,dist_zero_right]
    have hr := (div_le_iff₀ hℓ).mp h
    linarith only [hr]

theorem angularBump_properties : ContDiff ℝ ∞ angularBump ∧ Function.Even angularBump ∧
    (∀ z, angularBump z ∈ Icc (0:ℝ) 1) ∧ angularBump 0 = 1 ∧
    tsupport angularBump ⊆ Icc (-(1:ℝ)/2) (1/2) := by
  have hAtOne : expNegInvGlue 1 = Real.exp (-1) := by norm_num [expNegInvGlue]
  have hOne : Real.exp 1*expNegInvGlue 1 = 1 := by rw [hAtOne,← Real.exp_add]; norm_num
  refine ⟨contDiff_const.mul (expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))),
    fun z => by simp [angularBump],?_,by simpa only [angularBump,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using hOne,?_⟩
  · intro z
    refine ⟨mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _),?_⟩
    have hArg : 1-4*z^2 ≤ 1 := sub_le_self _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hArg) (Real.exp_pos _).le).trans_eq hOne
  · apply closure_minimal _ isClosed_Icc
    intro z hz
    have hz' : angularBump z ≠ 0 := hz
    have hPos : 0 < 1-4*z^2 := by
      by_contra! h
      exact hz' (by rw [angularBump,expNegInvGlue.zero_of_nonpos h,mul_zero])
    constructor <;> nlinarith only [hPos,sq_nonneg (z + 1/2),sq_nonneg (z-1/2)]

end ChaplyginBlowup.ManuscriptPacketCutoff
