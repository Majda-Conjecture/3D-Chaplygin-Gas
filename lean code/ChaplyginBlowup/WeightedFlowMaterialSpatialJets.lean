import ChaplyginBlowup.WeightedFlowMaterialRateL2
import ChaplyginBlowup.DerivativeWeightLpProduct

/-! The actual material derivative preserves the spatial derivative
class, with the weight on the time rate and on the velocity factor. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

set_option maxHeartbeats 12500000 in
theorem materialDerivative_weightedSpatialJets {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : SpaceTime → Space) (f : SpaceTime → E) (t : ℝ) (μ : Measure Space)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (χ : Space → ℝ) (hχ : Continuous χ)
    (hf : ContDiff ℝ 1 f) (hFs : ContDiff ℝ ∞ (fun x => f (t,x)))
    (hVs : ContDiff ℝ ∞ (fun x => v (t,x)))
    (hTime : ContDiff ℝ ∞ (fun x => directional (1,0) f (t,x)))
    {A K C D V : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hV : 0 ≤ V) :
    let J := fderiv ℝ (fun x => f (t,x))
    let Ut (x : Space) := directional (1,0) f (t,x)
    let W (x : Space) := v (t,x)
    (∀ m x, ‖iteratedFDeriv ℝ m J x‖ ≤ C*weight m A K) →
    (∀ m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m Ut x) p μ ≤ ENNReal.ofReal (D*weight m A K)) →
    (∀ m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m W x) p μ ≤ ENNReal.ofReal (V*weight m A K)) →
    ∀ m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => materialDerivative v f (t,y)) x) p μ ≤
      ENNReal.ofReal ((D+3*C*V)*weight m A K) := by
  intro J Ut W hJ hU hW m
  let B : (Space →L[ℝ] E) →L[ℝ] Space →L[ℝ] E := ContinuousLinearMap.id ℝ _
  let F (x : Space) := B (J x) (W x)
  have hJB : ContDiff ℝ ∞ J := hFs.fderiv_right (by simp)
  have hFB : ContDiff ℝ ∞ F := (B.contDiff.comp hJB).clm_apply hVs
  have hEq : (fun x => materialDerivative v f (t,x)) = Ut+F := funext fun x =>
    materialDerivative_eq_time_add_spatial_of_differentiableAt (hf.differentiable one_ne_zero (t,x))
  have hCont {g : Space → E} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
      AEStronglyMeasurable (fun x => χ x • iteratedFDeriv ℝ n g x) μ :=
    (hχ.smul (hg.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))).aestronglyMeasurable
  have hMeasV (n : ℕ) : AEStronglyMeasurable (fun x => χ x • iteratedFDeriv ℝ n W x) μ :=
    (hχ.smul (hVs.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))).aestronglyMeasurable
  have hF := eLpNorm_iteratedFDerivWithin_bilinear_le_weight B
    (f := J) (g := W) (O := univ)
    uniqueDiffOn_univ hJB.contDiffOn hVs.contDiffOn μ (Filter.Eventually.of_forall fun _ => mem_univ _)
    hp χ hA hK hK hC hV
    (fun n x _ => by simpa only [iteratedFDerivWithin_univ] using hJ n x)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hMeasV n)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hW n) m
  rw [max_self] at hF
  have hWeight : 0 ≤ weight m A K := by unfold weight; positivity
  have hNorm : ‖B‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hF₀ : eLpNorm (fun x => χ x • iteratedFDeriv ℝ m F x) p μ ≤ ENNReal.ofReal (3*C*V*weight m A K) := by
    have hF' : eLpNorm (fun x => χ x • iteratedFDeriv ℝ m F x) p μ ≤
        ENNReal.ofReal (3*‖B‖*C*V*weight m A K) := by
      simpa only [F,iteratedFDerivWithin_univ] using hF
    refine hF'.trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNorm (by norm_num : (0:ℝ) ≤ 3)) hC) hV) hWeight
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [hEq,iteratedFDeriv_add (hTime.of_le hm) (hFB.of_le hm)]
  have hAdd :
      (fun x => χ x • (iteratedFDeriv ℝ m Ut+iteratedFDeriv ℝ m F) x) =
        (fun x => χ x • iteratedFDeriv ℝ m Ut x)+(fun x => χ x • iteratedFDeriv ℝ m F x) := by
    funext x
    exact smul_add _ _ _
  rw [hAdd]
  calc
    _ ≤ eLpNorm (fun x => χ x • iteratedFDeriv ℝ m Ut x) p μ+
        eLpNorm (fun x => χ x • iteratedFDeriv ℝ m F x) p μ :=
      eLpNorm_add_le (hCont hTime m) (hCont hFB m) hp
    _ ≤ ENNReal.ofReal (D*weight m A K)+ENNReal.ofReal (3*C*V*weight m A K) := add_le_add (hU m) hF₀
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hD hWeight) (by positivity)]
      congr 1
      ring

end ChaplyginBlowup.Acoustic
