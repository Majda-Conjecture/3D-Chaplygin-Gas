import ChaplyginBlowup.Helmholtz
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-! For the normalized density 1 + a, solve the projection equation in the fixed space L²(dx) at each time and integrate the resulting estimates. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

abbrev Coefficient := Lp ℝ ∞ (volume : Measure Space)
abbrev SmallCoefficient := {a : Coefficient // ‖a‖ ≤ 1/2}
abbrev VelocityL2 := Fields (volume : Measure Space)
private abbrev Operators := VelocityL2 →L[ℝ] VelocityL2

def multiplyField : Coefficient →L[ℝ] Operators :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space).holderL volume ∞ 2 2

theorem multiplyField_ae (a : Coefficient) (H : VelocityL2) :
    (multiplyField a H : Space → Space) =ᵐ[volume] fun x => a x • H x :=
  ContinuousLinearMap.coeFn_holder _ _ _

theorem multiplyField_bound (a : Coefficient) : ‖multiplyField a‖ ≤ ‖a‖ := by
  have h : ‖multiplyField‖ ≤ 1 := calc
    _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖ :=
      ContinuousLinearMap.norm_holderL_le _
    _ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  simpa only [one_mul] using (multiplyField.le_opNorm a).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg a))

private theorem Q_bound : ‖projection (volume : Measure Space)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro H
  simpa only [one_mul] using projection_bound H

private def elliptic (a : Coefficient) : Operators := 1 + projection volume * multiplyField a

private theorem elliptic_unit (a : SmallCoefficient) : IsUnit (elliptic a) := by
  have hb : ‖-(projection volume * multiplyField a.val)‖ < 1 := by
    rw [norm_neg]
    calc
      _ ≤ ‖projection volume‖ * ‖multiplyField a.val‖ := norm_mul_le _ _
      _ ≤ 1 * ‖a.val‖ := mul_le_mul Q_bound (multiplyField_bound _) (norm_nonneg _) zero_le_one
      _ < 1 := by linarith [a.property]
  simpa only [elliptic, sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hb

/-- For each perturbation with ‖a‖∞ ≤ 1/2, define the projection on the same unweighted velocity space. -/
def normalizedProjection (a : SmallCoefficient) : Operators :=
  Ring.inverse (elliptic a) * (projection volume * (1 + multiplyField a.val))

theorem normalized_equation (a : SmallCoefficient) (H : VelocityL2) :
    normalizedProjection a H = projection volume (H + multiplyField a.val (H - normalizedProjection a H)) := by
  have h : elliptic a * normalizedProjection a = projection volume * (1 + multiplyField a.val) := by
    unfold normalizedProjection
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (elliptic_unit a), one_mul]
  have he := congrArg (fun L : Operators => L H) h
  change normalizedProjection a H + projection volume (multiplyField a.val (normalizedProjection a H)) =
    projection volume (H + multiplyField a.val H) at he
  rw [map_sub, map_add, map_sub]
  rw [map_add] at he
  calc
    _ = (projection volume H + projection volume (multiplyField a.val H)) -
        projection volume (multiplyField a.val (normalizedProjection a H)) := eq_sub_of_add_eq he
    _ = _ := by abel

theorem normalized_mem (a : SmallCoefficient) (H : VelocityL2) :
    normalizedProjection a H ∈ gradientSpace volume := by
  rw [normalized_equation]
  exact projection_mem _

theorem eq_normalized_of_equation (a : SmallCoefficient) (H G : VelocityL2)
    (he : G = projection volume (H + multiplyField a.val (H-G))) :
    G = normalizedProjection a H := by
  have h : elliptic a G = (projection volume * (1 + multiplyField a.val)) H := by
    change G + projection volume (multiplyField a.val G) = projection volume (H + multiplyField a.val H)
    rw [map_sub, map_add, map_sub] at he
    rw [map_add]
    calc
      _ = (projection volume H + (projection volume (multiplyField a.val H) -
          projection volume (multiplyField a.val G))) + projection volume (multiplyField a.val G) :=
        congrArg (· + projection volume (multiplyField a.val G)) he
      _ = _ := by abel
  calc
    G = (1 : Operators) G := rfl
    _ = (Ring.inverse (elliptic a) * elliptic a) G := by rw [Ring.inverse_mul_cancel _ (elliptic_unit a)]
    _ = normalizedProjection a H := congrArg (fun v : VelocityL2 => (Ring.inverse (elliptic a) : Operators) v) h

theorem normalized_bound (a : SmallCoefficient) (H : VelocityL2) :
    ‖normalizedProjection a H‖ ≤ 3 * ‖H‖ := by
  let G := normalizedProjection a H
  have eqn : G = projection volume (H + multiplyField a.val (H-G)) := normalized_equation a H
  have hmul : ‖multiplyField a.val‖ ≤ 1/2 := (multiplyField_bound _).trans a.property
  have hG : ‖G‖ ≤ ‖H‖ + (1/2) * (‖H‖ + ‖G‖) := calc
    ‖G‖ = ‖projection volume (H + multiplyField a.val (H-G))‖ := congrArg norm eqn
    _ ≤ ‖H + multiplyField a.val (H-G)‖ := projection_bound _
    _ ≤ ‖H‖ + ‖multiplyField a.val (H-G)‖ := norm_add_le _ _
    _ ≤ ‖H‖ + (1/2) * (‖H‖ + ‖G‖) := by
      gcongr 1
      exact ((multiplyField a.val).le_opNorm _).trans
        (mul_le_mul hmul (norm_sub_le _ _) (norm_nonneg _) (by norm_num))
  change ‖G‖ ≤ 3 * ‖H‖
  linarith

theorem normalized_continuous : Continuous normalizedProjection := by
  have hM : Continuous (fun a : SmallCoefficient => multiplyField a.val) :=
    multiplyField.continuous.comp continuous_subtype_val
  have hE : Continuous (fun a : SmallCoefficient => elliptic a) :=
    continuous_const.add (continuous_const.mul hM)
  have hinv : Continuous (fun a : SmallCoefficient => Ring.inverse (elliptic a)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨b,hb⟩ := elliptic_unit a
    have h := NormedRing.inverse_continuousAt b
    rw [hb] at h
    change ContinuousAt (Ring.inverse ∘ (fun a : SmallCoefficient => elliptic a.val)) a
    exact ContinuousAt.comp (f := fun b : SmallCoefficient => elliptic b.val) (x := a) h hE.continuousAt
  exact hinv.mul (continuous_const.mul (continuous_const.add hM))

/-- The L¹ₜL²ₓ gradient estimate for the ordinary source holds for any time measure. -/
theorem normalized_time_bound {ι : Type*} [MeasurableSpace ι] {τ : Measure ι}
    {a : ι → SmallCoefficient} (ha : AEStronglyMeasurable a τ)
    {H : ι → VelocityL2} (hH : Integrable H τ) :
    Integrable (fun t => normalizedProjection (a t) (H t)) τ ∧
    (∫ t, ‖normalizedProjection (a t) (H t)‖ ∂τ) ≤ 3 * ∫ t, ‖H t‖ ∂τ := by
  have hc : Continuous (fun p : SmallCoefficient × VelocityL2 => normalizedProjection p.1 p.2) :=
    (normalized_continuous.comp continuous_fst).clm_apply continuous_snd
  have hmeas := hc.comp_aestronglyMeasurable (ha.prodMk hH.1)
  have hdom : Integrable (fun t => (3:ℝ) * ‖H t‖) τ := hH.norm.const_mul 3
  have hb : ∀ᵐ t ∂τ, ‖normalizedProjection (a t) (H t)‖ ≤ 3 * ‖H t‖ :=
    Eventually.of_forall (fun t => normalized_bound (a t) (H t))
  have hi : Integrable (fun t => normalizedProjection (a t) (H t)) τ := hdom.mono' hmeas hb
  refine ⟨hi, ?_⟩
  simpa only [integral_const_mul] using integral_mono_ae hi.norm hdom hb

end ChaplyginBlowup.Helmholtz
