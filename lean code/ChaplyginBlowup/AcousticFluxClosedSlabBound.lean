import ChaplyginBlowup.AcousticActualFluxSourceSplit

/-! The paired physical acoustic flux is an L∞ coefficient on each
original spatial slice under the manuscript sound and velocity bounds. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz

local notation "Fibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 2600000 in
theorem acousticFluxPairMap_norm_le {a b c : ℝ} {v : Space}
    (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) (hv : ‖v‖ ≤ b) :
    ‖acousticFluxPairMap c v‖ ≤ a⁻¹+b^3+2*b := by
  have hc := ha.trans_le hac
  have hb := hc.le.trans hcb
  apply opNorm_le_bound _ (by positivity)
  intro z
  let p := z.fst
  let q := z.snd
  have hp : |p| ≤ ‖z‖ := WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hq : ‖q‖ ≤ ‖z‖ := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z
  have hz : z = energyPairMap (p,q) := rfl
  have hcInv : |c⁻¹| ≤ a⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hc)]
    exact (inv_le_inv₀ hc ha).mpr hac
  have hcCube : |c^3| ≤ b^3 := by
    rw [abs_of_nonneg (pow_nonneg hc.le _)]
    exact pow_le_pow_left₀ hc.le hcb _
  have hB : |scalarFlux c v q p| ≤ b^3*‖z‖+b*‖z‖ := by
    unfold scalarFlux
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul hcCube hp (abs_nonneg _) (by positivity))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hv hq (norm_nonneg _) hb))
  have hA : ‖vectorFlux c v q p‖ ≤ a⁻¹*‖z‖+b*‖z‖ := by
    unfold vectorFlux
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hcInv hq (norm_nonneg _) (by positivity))
      (by simpa only [mul_comm |p| ‖v‖] using mul_le_mul hv hp (abs_nonneg _) hb)
  have he : acousticFluxPairMap c v z = energyPairMap (scalarFlux c v q p,vectorFlux c v q p) :=
    (congrArg (acousticFluxPairMap c v) hz).trans (acousticFluxPairMap_apply c p v q)
  rw [he,WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖scalarFlux c v q p‖^2+‖vectorFlux c v q p‖^2) ≤ _
  rw [Real.norm_eq_abs]
  have hsum : Real.sqrt (|scalarFlux c v q p|^2+‖vectorFlux c v q p‖^2) ≤
      |scalarFlux c v q p|+‖vectorFlux c v q p‖ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hprod := mul_nonneg (abs_nonneg (scalarFlux c v q p)) (norm_nonneg (vectorFlux c v q p))
    nlinarith only [hprod]
  exact hsum.trans ((add_le_add hB hA).trans_eq (by ring))

/-- The required L∞ coefficient membership is a consequence of the
original finite background and speed bounds. -/
theorem acousticFluxPairMap_memLp_top_on_closedSlab {T a b : ℝ} (ha : 0 < a)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hB : ∀ t ∈ Icc 0 T, ∀ x, a ≤ c (t,x) ∧ c (t,x) ≤ b ∧ ‖v (t,x)‖ ≤ b) :
    ∀ t ∈ Icc 0 T, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ⊤ (volume : Measure Space) := by
  intro t ht
  have hz (z : SpaceTime) (hz' : z ∈ Icc 0 T ×ˢ (univ : Set Space)) : c z ≠ 0 :=
    (ha.trans_le (hB z.1 hz'.1 z.2).1).ne'
  have hC := (acousticFluxPairMap_contDiffOn hc hz hv).continuousOn
  have htC : Continuous (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) := continuousOn_univ.mp
    (hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht,trivial⟩))
  exact memLp_top_of_bound htC.aestronglyMeasurable (a⁻¹+b^3+2*b)
    (Eventually.of_forall fun x => acousticFluxPairMap_norm_le ha (hB t ht x).1 (hB t ht x).2.1 (hB t ht x).2.2)

end ChaplyginBlowup.Acoustic
