import ChaplyginBlowup.AcousticCutoffEnvelopeBudget
import ChaplyginBlowup.SoundEnthalpyCalculus
import ChaplyginBlowup.JacobiPhysicalCoefficients

/-! The original radial bounds force the off-shell momentum residual to
vanish at spatial infinity on each interior time slice. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Acoustic

theorem momentumResidual_tendsto_zero_of_radial_envelope {t C V : ℝ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (hMono : AntitoneOn B (Ioi 0)) (hB : ∀ r, 0 ≤ B r)
    (hFin : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≠ ⊤)
    (hc : ∀ x, DifferentiableAt ℝ c (t,x)) (hv : ∀ x, DifferentiableAt ℝ v (t,x))
    (hC : ∀ x, |c (t,x)| ≤ C) (hV : ∀ x, ‖v (t,x)‖ ≤ V)
    (hDt : ∀ x, ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖)
    (hDx : ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) :
    Tendsto (fun x => momentumResidual (fun z => (c z)⁻¹) v (t,x)) (cocompact Space) (𝓝 0) := by
  let ρ (z : SpaceTime) := (c z)⁻¹
  have he : chaplyginEnthalpy ρ = fun z => (1-c z^2)/2 := by
    funext z
    simp only [chaplyginEnthalpy,ρ,inv_inv]
  have hBound (x : Space) : ‖momentumResidual ρ v (t,x)‖ ≤ (1+V+C)*B ‖x‖ := by
    have hDiff : DifferentiableAt ℝ (chaplyginEnthalpy ρ) (t,x) := by
      rw [he]
      have hcj := hc x
      fun_prop
    have hx : DifferentiableAt ℝ (fun y => c (t,y)) x :=
      (hc x).comp x (hasFDerivAt_prodMk_right t x).differentiableAt
    have hS : fderiv ℝ (fun y => v (t,y)) x =
        (fderiv ℝ v (t,x)).comp (inr ℝ ℝ Space) :=
      ((hv x).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    have hMat : materialDerivative v v (t,x) = fderiv ℝ v (t,x) (1,0)+
        fderiv ℝ (fun y => v (t,y)) x (v (t,x)) := by
      rw [hS]
      change fderiv ℝ v (t,x) (1,v (t,x)) = fderiv ℝ v (t,x) (1,0)+fderiv ℝ v (t,x) (0,v (t,x))
      rw [← map_add,show ((1,0) : SpaceTime)+(0,v (t,x)) = (1,v (t,x)) by simp]
    have hg : ‖spatialGradient (chaplyginEnthalpy ρ) (t,x)‖ ≤ C*B ‖x‖ := by
      rw [spatialGradient_slice hDiff,he,enthalpy_gradient_of_soundSpeed hx,norm_smul,Real.norm_eq_abs,abs_neg,
        gradient,LinearIsometryEquiv.norm_map]
      exact mul_le_mul (hC x) (hDx x).1 (norm_nonneg _) ((abs_nonneg _).trans (hC x))
    have ha := ((fderiv ℝ (fun y => v (t,y)) x).le_opNorm (v (t,x))).trans
      (mul_le_mul (hDx x).2 (hV x) (norm_nonneg _) (hB _))
    calc
      _ ≤ ‖materialDerivative v v (t,x)‖+‖spatialGradient (chaplyginEnthalpy ρ) (t,x)‖ := norm_add_le _ _
      _ ≤ (‖fderiv ℝ v (t,x) (1,0)‖+‖fderiv ℝ (fun y => v (t,y)) x (v (t,x))‖)+C*B ‖x‖ := by
        rw [hMat]
        exact add_le_add (norm_add_le _ _) hg
      _ ≤ (B ‖x‖+B ‖x‖*V)+C*B ‖x‖ := add_le_add (add_le_add (hDt x) ha) le_rfl
      _ = _ := by ring
  let M := (eLpNorm B 1 (volume.restrict (Ioi (0:ℝ)))).toReal
  have hNorm : Tendsto (fun x : Space => ‖x‖) (cocompact Space) atTop := tendsto_norm_cocompact_atTop
  have hRad : Tendsto (fun x : Space => B ‖x‖) (cocompact Space) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x => hB ‖x‖) ?_ (hNorm.const_div_atTop M)
    filter_upwards [hNorm.eventually_gt_atTop 0] with x hx
    exact (le_div_iff₀ hx).mpr ((mul_comm _ _).trans_le (radial_mul_envelope_le hMono (fun r _ => hB r) hFin hx))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hBound (by simpa only [mul_zero] using hRad.const_mul (1+V+C))

end ChaplyginBlowup.Acoustic
