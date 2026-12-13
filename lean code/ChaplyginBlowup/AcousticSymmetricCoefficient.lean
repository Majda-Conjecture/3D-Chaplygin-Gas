import ChaplyginBlowup.AcousticKineticNorm
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The actual symmetric first-order coefficient of the scalar/vector acoustic system. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

abbrev AcousticFibre := WithLp 2 (ℝ × Space)

/-- Exchange the scalar with the component of the vector in the given direction. -/
def acousticExchange (e : Space) : AcousticFibre →L[ℝ] AcousticFibre :=
  energyPairMap.comp (((innerSL ℝ e).comp (WithLp.sndL 2 ℝ ℝ Space)).prod
    (((ContinuousLinearMap.id ℝ ℝ).smulRight e).comp (WithLp.fstL 2 ℝ ℝ Space)))

theorem acousticExchange_apply (e : Space) (U : AcousticFibre) :
    acousticExchange e U = energyPairMap (⟪e,U.snd⟫, U.fst • e) := rfl

theorem acousticExchange_inner (e : Space) (U Y : AcousticFibre) :
    ⟪U,acousticExchange e Y⟫ = ⟪acousticExchange e U,Y⟫ := by
  simp only [acousticExchange_apply,WithLp.prod_inner_apply,Real.inner_apply]
  change U.fst * ⟪e,Y.snd⟫ + ⟪U.snd,Y.fst • e⟫ =
    ⟪e,U.snd⟫ * Y.fst + ⟪U.fst • e,Y.snd⟫
  rw [real_inner_smul_right,real_inner_smul_left,real_inner_comm e U.snd]
  ring

theorem acousticExchange_norm_le (e : Space) : ‖acousticExchange e‖ ≤ ‖e‖ := by
  apply opNorm_le_bound _ (norm_nonneg e)
  intro U
  rw [acousticExchange_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg e) (norm_nonneg U))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  change ‖⟪e,U.snd⟫‖^2 + ‖U.fst • e‖^2 ≤ ‖e‖^2 * (‖U.fst‖^2 + ‖U.snd‖^2)
  rw [norm_smul, mul_pow, mul_add,Real.norm_eq_abs]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e U.snd) 2
  rw [mul_pow] at h
  linarith only [h]

/-- On (`c² ϱ, ∇ψ`), the generator in direction `e` is
`−(v·e) I + c acousticExchange e`. -/
def acousticPrincipal (e : Space) (c : ℝ) (v : Space) : AcousticFibre →L[ℝ] AcousticFibre :=
  -(⟪v,e⟫) • ContinuousLinearMap.id ℝ AcousticFibre + c • acousticExchange e

theorem acousticPrincipal_apply (e : Space) (c : ℝ) (v : Space) (U : AcousticFibre) :
    acousticPrincipal e c v U = -(⟪v,e⟫) • U + c • energyPairMap (⟪e,U.snd⟫,U.fst • e) := by
  simp only [acousticPrincipal,add_apply,smul_apply,id_apply,acousticExchange_apply]

theorem acousticPrincipal_inner (e : Space) (c : ℝ) (v : Space) (U Y : AcousticFibre) :
    ⟪U,acousticPrincipal e c v Y⟫ = ⟪acousticPrincipal e c v U,Y⟫ := by
  simp only [acousticPrincipal,add_apply,smul_apply,id_apply,
    inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,acousticExchange_inner]

theorem acousticPrincipal_norm_le (e : Space) (c : ℝ) (v : Space) :
    ‖acousticPrincipal e c v‖ ≤ (‖v‖ + |c|) * ‖e‖ := by
  have hv := abs_real_inner_le_norm v e
  have hc := mul_le_mul_of_nonneg_left (acousticExchange_norm_le e) (abs_nonneg c)
  unfold acousticPrincipal
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_neg,ContinuousLinearMap.norm_id, mul_one,Real.norm_eq_abs,
    Real.norm_eq_abs,add_mul]
  exact add_le_add hv hc

theorem acousticPrincipal_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (e : Space) {c : E → ℝ} {v : E → Space}
    (hc : ContDiff ℝ n c) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun x => acousticPrincipal e (c x) (v x)) :=
  ((hv.inner ℝ contDiff_const).neg.smul contDiff_const).add (hc.smul contDiff_const)

end ChaplyginBlowup.Acoustic
