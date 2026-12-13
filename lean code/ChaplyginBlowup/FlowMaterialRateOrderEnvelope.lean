import ChaplyginBlowup.WeightedFlowMaterialSpatialJets
import ChaplyginBlowup.ManuscriptFlowOrderEnvelope
import ChaplyginBlowup.DerivativeWeightOrderEnvelope

/-! In the material rate of velocity or its Jacobian, the weight is
kept on the time derivative or on the actual transporting velocity. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

private theorem eLpNorm_spatialJet_density_sq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : Space → W} (hw : ContDiff ℝ ∞ w) {χ : Space → ℝ} (hχ : Continuous χ)
    (hχ₀ : ∀ x, 0 ≤ χ x) (m : ℕ) :
    eLpNorm (iteratedFDeriv ℝ m w) 2 (densityMeasure fun x => (χ x)^2) =
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m w x) 2 volume :=
  eLpNorm_density_sq hχ hχ₀ (hw.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))

set_option maxHeartbeats 10500000 in
theorem materialDerivative_weighted_orderEnvelope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : SpaceTime → Space) (f : SpaceTime → E) (t : ℝ) {a R C G : ℝ}
    (hC : 1 ≤ C) (hG : 1 ≤ G) (hf : ContDiff ℝ 1 f) :
    let J := fderiv ℝ (fun x => f (t,x))
    let V (x : Space) := v (t,x)
    let Ft (x : Space) := directional (1,0) f (t,x)
    let D (x : Space) := materialDerivative v f (t,x)
    let χ := conjugatingWeight a R
    let μ := densityMeasure fun x => (χ x)^2
    ContDiff ℝ ∞ (fun x => f (t,x)) → ContDiff ℝ ∞ V → ContDiff ℝ ∞ Ft →
    (∀ m x, ‖iteratedFDeriv ℝ m J x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    (∀ m, eLpNorm (iteratedFDeriv ℝ m V) 2 μ ≤ ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^16))) →
    (∀ m, eLpNorm (iteratedFDeriv ℝ m Ft) 2 μ ≤ ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^16))) →
    ContDiff ℝ ∞ D ∧ ∀ m,
      eLpNorm (iteratedFDeriv ℝ m D) 2 μ ≤ ENNReal.ofReal (Real.exp (((2:ℝ)^16+7)*C*G*((m:ℝ)+1)^16)) := by
  intro J V Ft D χ μ hF hV hFt hJ hVjet hTjet
  let g := C*G
  let A := (2:ℝ)^16*g
  let H := Real.exp g
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le hC hG
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (zero_le_one.trans hg)
  have hH : 1 ≤ H := Real.one_le_exp (zero_le_one.trans hg)
  have hχ : Continuous χ := (conjugatingWeight_contDiff a R).continuous
  have hχ₀ (x : Space) : 0 ≤ χ x := (conjugatingWeight_pos a R x).le
  have hJs : ContDiff ℝ ∞ J := hF.fderiv_right (by simp)
  have hD : D = Ft+fun x => J x (V x) := funext fun x =>
    materialDerivative_eq_time_add_spatial_of_differentiableAt (hf.differentiable one_ne_zero (t,x))
  have hDs : ContDiff ℝ ∞ D := by rw [hD]; exact hFt.add (hJs.clm_apply hV)
  have hBound (m : ℕ) : Real.exp (C*G*((m:ℝ)+1)^16) ≤ H*weight m A 1 :=
    manuscriptFlow_orderEnvelope_le_weight (zero_le_one.trans hC) hG m
  refine ⟨hDs,?_⟩
  intro m
  change eLpNorm (iteratedFDeriv ℝ m D) 2 (densityMeasure fun x => (χ x)^2) ≤ _
  rw [eLpNorm_spatialJet_density_sq hDs hχ hχ₀]
  have h := materialDerivative_weightedSpatialJets v f t volume (by norm_num : (1:ℝ≥0∞)≤2)
    χ hχ hf hF hV hFt hA zero_le_one (zero_le_one.trans hH) (zero_le_one.trans hH) (zero_le_one.trans hH)
    (fun m x => (hJ m x).trans (hBound m))
    (fun m => (eLpNorm_spatialJet_density_sq hFt hχ hχ₀ m).symm.le.trans
      ((hTjet m).trans (ENNReal.ofReal_le_ofReal (hBound m))))
    (fun m => (eLpNorm_spatialJet_density_sq hV hχ hχ₀ m).symm.le.trans
      ((hVjet m).trans (ENNReal.ofReal_le_ofReal (hBound m)))) m
  let L := H+3*H*H
  have hL₁ : 1 ≤ L := hH.trans (le_add_of_nonneg_right (by positivity))
  have hLX : L ≤ Real.exp (5*g) := by
    have hH₂ : H ≤ H*H := le_mul_of_one_le_right (zero_le_one.trans hH) hH
    have hFour : (4:ℝ) ≤ Real.exp (3*g) := by linarith only [hg,Real.add_one_le_exp (3*g)]
    calc
      _ ≤ 4*H^2 := by dsimp only [L]; nlinarith only [hH₂]
      _ ≤ Real.exp (3*g)*H^2 := mul_le_mul_of_nonneg_right hFour (sq_nonneg _)
      _ = _ := by
        dsimp only [H]
        rw [pow_two,← Real.exp_add,← Real.exp_add]
        congr 1
        ring
  have hLlog := Real.log_le_log (zero_lt_one.trans_le hL₁) hLX
  rw [Real.log_exp] at hLlog
  have hCost : Real.log L+Real.log 1+A+2 ≤ ((2:ℝ)^16+7)*g := by
    dsimp only [A]
    norm_num at ⊢
    linarith only [hLlog,hg]
  refine h.trans (ENNReal.ofReal_le_ofReal ((scaledWeight_le_orderEnvelope hL₁ le_rfl hA m).trans ?_))
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hCost (by positivity)).trans_eq (by dsimp only [g]; ring)

end ChaplyginBlowup.Acoustic
