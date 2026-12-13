import ChaplyginBlowup.ClosedSobolevJacobiCurvatureBound
import ChaplyginBlowup.WeightedFlowMeasure

/-! In the material derivative, place the actual differentiated
Eulerian field and the velocity factor in the weighted spatial norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

theorem materialDerivative_weightedSlice_L2 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : SpaceTime → Space) (f : SpaceTime → E) (t : ℝ) (μ : Measure Space)
    (hf : ContDiff ℝ 1 f) (hv : Continuous (fun x => v (t,x)))
    {K : ℝ} (hK : 0 ≤ K)
    (hSpatial : ∀ x, ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ K)
    (hVel : MemLp (fun x => v (t,x)) 2 μ)
    (hTime : MemLp (fun x => directional (1,0) f (t,x)) 2 μ) :
    let F := fun x => materialDerivative v f (t,x)
    MemLp F 2 μ ∧ lpNorm F 2 μ ≤
      lpNorm (fun x => directional (1,0) f (t,x)) 2 μ+K*lpNorm (fun x => v (t,x)) 2 μ := by
  intro F
  let Fₜ (x : Space) := directional (1,0) f (t,x)
  let J (x : Space) := fderiv ℝ (fun y => f (t,y)) x
  let V (x : Space) := v (t,x)
  let G (x : Space) := J x (V x)
  have he : F = Fₜ+G := funext fun x =>
    materialDerivative_eq_time_add_spatial_of_differentiableAt (hf.differentiable (by simp) (t,x))
  have hJ : Continuous J := by
    have hSmooth : ContDiff ℝ 1 (fun y => f (t,y)) := hf.comp (contDiff_const.prodMk contDiff_id)
    exact hSmooth.continuous_fderiv (by simp)
  have hGc : Continuous G := hJ.clm_apply hv
  have hScale : MemLp (K • fun x => ‖V x‖) 2 μ := hVel.norm.const_smul K
  have hMul (x : Space) : ‖G x‖ ≤ (K • fun x => ‖V x‖) x :=
    ((J x).le_opNorm (V x)).trans (mul_le_mul_of_nonneg_right (hSpatial x) (norm_nonneg _))
  have hG : MemLp G 2 μ := hScale.of_le hGc.aestronglyMeasurable (Eventually.of_forall fun x => by
    simpa only [Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg hK (norm_nonneg (V x)))]
      using hMul x)
  have hBound : lpNorm G 2 μ ≤ K*lpNorm V 2 μ := calc
    _ ≤ lpNorm (K • fun x => ‖V x‖) 2 μ := lpNorm_mono_real hScale hMul
    _ = _ := by rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hK,lpNorm_norm hVel.1]
  rw [he]
  exact ⟨hTime.add hG,(lpNorm_add_le hTime (by norm_num)).trans (add_le_add le_rfl hBound)⟩

theorem materialDerivative_alongFlow_weightedSlice_L2 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : SpaceTime → Space) (f : SpaceTime → E) (t : ℝ) (μ : Measure Space)
    (hf : ContDiff ℝ 1 f) (hv : Continuous (fun x => v (t,x)))
    {K : ℝ} (hK : 0 ≤ K)
    (hSpatial : ∀ x, ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ K)
    (hVel : MemLp (fun x => v (t,x)) 2 μ)
    (hTime : MemLp (fun x => directional (1,0) f (t,x)) 2 μ)
    {X : Space → Space} (hX : Measurable X)
    {C : ℝ} (hC : 0 ≤ C) (hMap : μ.map X ≤ ENNReal.ofReal C • μ) :
    let F := fun x => materialDerivative v f (t,X x)
    MemLp F 2 μ ∧ lpNorm F 2 μ ≤ C^(1/2:ℝ)*
      (lpNorm (fun x => directional (1,0) f (t,x)) 2 μ+K*lpNorm (fun x => v (t,x)) 2 μ) := by
  intro F
  obtain ⟨hMem,hBound⟩ := materialDerivative_weightedSlice_L2 v f t μ hf hv hK hSpatial hVel hTime
  obtain ⟨hF,hFlow⟩ := weighted_lpNorm_comp_of_map_le hX hC hMap hMem
  have hExponent : (1/(2:ℝ≥0∞)).toReal = (1/2:ℝ) := by rw [ENNReal.toReal_div]; norm_num
  rw [hExponent] at hFlow
  exact ⟨hF,hFlow.trans (mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg hC _))⟩

end ChaplyginBlowup.Acoustic
