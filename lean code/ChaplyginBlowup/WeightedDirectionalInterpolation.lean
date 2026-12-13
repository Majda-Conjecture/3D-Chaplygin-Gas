import ChaplyginBlowup.Equation
import ChaplyginBlowup.OrderedDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The integration by parts in the weighted interpolation used for
the particle flow. The differentiated weight contributes its actual
first derivative. Compact support is used at this step of the argument. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff RealInnerProductSpace

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasFDerivAt_normPower_smul (u : E) {q : ℝ} (hq : 0 < q) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (fun z : E => ‖z‖^q • z) L u ∧
      ∀ v, ‖L v‖ ≤ (q+1)*‖u‖^q*‖v‖ := by
  by_cases hu : u = 0
  · subst u
    refine ⟨0,HasFDerivAt.of_isLittleO ?_,?_⟩
    · apply Asymptotics.isLittleO_iff.mpr
      intro c hc
      have hlim : Tendsto (fun z : E => ‖z‖^q) (𝓝 0) (𝓝 0) := by
        have hC : ContinuousAt (fun z : E => ‖z‖^q) (0:E) :=
          continuousAt_id.norm.rpow_const (.inr hq.le)
        have he : ‖(0:E)‖^q = 0 := by rw [norm_zero,Real.zero_rpow hq.ne']
        change Tendsto (fun z : E => ‖z‖^q) (𝓝 0) (𝓝 (‖(0:E)‖^q)) at hC
        rwa [he] at hC
      filter_upwards [hlim.eventually (gt_mem_nhds hc)] with z hz
      simpa only [smul_zero,sub_zero,zero_apply,norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)] using
        mul_le_mul_of_nonneg_right hz.le (norm_nonneg z)
    · intro v
      simp [Real.zero_rpow hq.ne']
  have hn := norm_pos_iff.mpr hu
  have hPower : HasFDerivAt (fun z : E => ‖z‖^q)
      ((q*‖u‖^(q-2)) • innerSL ℝ u) u := by
    apply HasStrictFDerivAt.hasFDerivAt
    convert! (hasStrictFDerivAt_norm_sq u).rpow_const (p := q/2) (by simp [hu]) using 0
    simp_rw [← Real.rpow_natCast_mul (norm_nonneg _),← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    ring_nf
  have hH := hPower.smul (hasFDerivAt_id u)
  refine ⟨_,hH,fun v => ?_⟩
  change ‖‖u‖^q • v + ((q*‖u‖^(q-2))*⟪u,v⟫_ℝ) • u‖ ≤ _
  rw [show (q+1)*‖u‖^q*‖v‖ = ‖u‖^q*‖v‖ + q*(‖u‖^q*‖v‖) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hq.le
      (Real.rpow_nonneg (norm_nonneg _) _))]
    calc
      _ ≤ (q*‖u‖^(q-2))*(‖u‖*‖v‖)*‖u‖ := by
        gcongr
        exact abs_real_inner_le_norm u v
      _ = q*(‖u‖^q*‖v‖) := by
        rw [show (q*‖u‖^(q-2))*(‖u‖*‖v‖)*‖u‖ = q*(‖u‖^(q-2)*‖u‖^2*‖v‖) by ring,
          ← Real.rpow_natCast ‖u‖ 2,← Real.rpow_add hn]
        norm_num

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option maxHeartbeats 6500000 in
/-- Integrate a differentiated factor against its own norm power, with the
loss from differentiating the weight. The estimate uses genuine spatial
derivatives and the Bochner integral on the physical space. -/
theorem weighted_directional_rpow_integral_le
    {g : Space → E} (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x, 0 ≤ w x)
    (d : Space) {L p : ℝ} (hp : 2 < p)
    (hDw : ∀ x, ‖directional d w x‖ ≤ L*w x) :
    (∫ x, w x*‖directional d g x‖^p) ≤
      ∫ x, w x*(‖g x‖*(‖directional d g x‖^(p-2)*
        ((p-1)*‖directional d (directional d g) x‖ + L*‖directional d g x‖))) := by
  let q := p-2
  have hq : 0 < q := sub_pos.mpr hp
  let u := directional d g
  let du := directional d u
  let H (z : E) := ‖z‖^q • z
  let V (x : Space) := w x • H (u x)
  let D (x : Space) := w x*(‖g x‖*(‖u x‖^q*((p-1)*‖du x‖+L*‖u x‖)))
  have hu : ContDiff ℝ ∞ u :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ d hg.contDiffOn)
  have hdu : Continuous du :=
    (contDiffOn_univ.mp (directional_contDiffOn isOpen_univ d hu.contDiffOn)).continuous
  have hcH : Continuous H := ((Real.continuous_rpow_const hq.le).comp continuous_norm).smul continuous_id
  have hcV : Continuous V := hw.continuous.smul (hcH.comp hu.continuous)
  have hDV (x : Space) : DifferentiableAt ℝ V x ∧
      ‖directional d V x‖ ≤ w x*(‖u x‖^q*((p-1)*‖du x‖+L*‖u x‖)) := by
    obtain ⟨A,hA,hNorm⟩ := hasFDerivAt_normPower_smul (u x) hq
    have hU := (hu.differentiable (by simp) x).hasFDerivAt
    have hW := (hw.differentiable (by simp) x).hasFDerivAt
    have hV := hW.smul (hA.comp x hU)
    change HasFDerivAt V _ x at hV
    refine ⟨hV.differentiableAt,?_⟩
    rw [directional,hV.fderiv]
    change ‖w x • A (du x) + directional d w x • H (u x)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hw₀ x)]
    have hH (y : E) : ‖H y‖ = ‖y‖^q*‖y‖ := by
      change ‖‖y‖^q • y‖ = _
      rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hH]
    calc
      _ ≤ w x*((q+1)*‖u x‖^q*‖du x‖) + (L*w x)*(‖u x‖^q*‖u x‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hNorm _) (hw₀ x))
          (mul_le_mul_of_nonneg_right (hDw x) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
      _ = _ := by dsimp only [q]; ring
  have hDi : Integrable D volume := by
    have hc : Continuous D := hw.continuous.mul (hg.continuous.norm.mul
      (((Real.continuous_rpow_const hq.le).comp hu.continuous.norm).mul
        ((continuous_const.mul hdu.norm).add (continuous_const.mul hu.continuous.norm))))
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hgK (fun x hx => by
        by_contra h
        have hz : g x = 0 := image_eq_zero_of_notMem_tsupport h
        exact hx (by simp [D,hz])))
  have hDVbound (x : Space) : |⟪g x,directional d V x⟫_ℝ| ≤ D x := by
    refine (abs_real_inner_le_norm (g x) (directional d V x)).trans ?_
    exact (mul_le_mul_of_nonneg_left (hDV x).2 (norm_nonneg _)).trans_eq (by
      dsimp only [D]
      ring)
  have hDVmeas : Measurable (directional d V) :=
    measurable_fderiv_apply_const (𝕜 := ℝ) (f := V) d
  have hi1 : Integrable (fun x => ⟪g x,directional d V x⟫_ℝ) volume := by
    have hInner : Continuous (fun z : E × E => ⟪z.1,z.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    exact hDi.mono' (hInner.measurable.comp
      (hg.continuous.measurable.prodMk hDVmeas)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hDVbound x)
  have hi2 : Integrable (fun x => ⟪u x,V x⟫_ℝ) volume := by
    apply (hu.continuous.inner (𝕜 := ℝ) hcV).integrable_of_hasCompactSupport
    have huK : HasCompactSupport u := HasCompactSupport.fderiv_apply ℝ hgK d
    apply HasCompactSupport.of_support_subset_isCompact huK
    intro x hx
    by_contra h
    have hz : u x = 0 := image_eq_zero_of_notMem_tsupport h
    exact hx (by simp [hz])
  have hi3 : Integrable (fun x => ⟪g x,V x⟫_ℝ) volume := by
    apply (hg.continuous.inner (𝕜 := ℝ) hcV).integrable_of_hasCompactSupport
    exact HasCompactSupport.of_support_subset_isCompact hgK (fun x hx => by
      by_contra h
      have hz : g x = 0 := image_eq_zero_of_notMem_tsupport h
      exact hx (by simp [hz]))
  have hParts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := d) hi2 hi1 hi3
    (fun x _ => hg.differentiable (by simp) x) (fun x _ => (hDV x).1)
  have hEq (x : Space) : ⟪u x,V x⟫_ℝ = w x*‖u x‖^p := by
    simp only [V,H,real_inner_smul_right,real_inner_self_eq_norm_sq]
    congr 1
    calc
      ‖u x‖^q * ‖u x‖^(2:ℕ) = ‖u x‖^q * ‖u x‖^(2:ℝ) := by
        exact congrArg (‖u x‖^q * ·) (Real.rpow_natCast ‖u x‖ 2).symm
      _ = ‖u x‖^(q+2) := (Real.rpow_add_of_nonneg (norm_nonneg _) hq.le (by norm_num)).symm
      _ = _ := by rw [show q+2 = p by dsimp [q]; ring]
  calc
    (∫ x, w x*‖u x‖^p) = ∫ x, ⟪u x,V x⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun x => (hEq x).symm)
    _ = -(∫ x, ⟪g x,directional d V x⟫_ℝ) := by
      change (∫ x, ⟪g x,directional d V x⟫_ℝ) = -(∫ x, ⟪u x,V x⟫_ℝ) at hParts
      linarith only [hParts]
    _ ≤ ∫ x, D x := by
      rw [← integral_neg]
      exact integral_mono hi1.neg hDi (fun x => (neg_le_abs _).trans (hDVbound x))

end ChaplyginBlowup
