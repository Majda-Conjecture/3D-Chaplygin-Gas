import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The pointwise application of a continuous operator trace to a field
trace is the bounded bilinear operation on the original time interval. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def traceClmApplication {T : ℝ} (A : Trace T (E →L[ℝ] F)) (u : Trace T E) : Trace T F :=
  ⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩

/-- Apply a continuous path of operators to the same field path. -/
def traceClmApply (T : ℝ) : Trace T (E →L[ℝ] F) →L[ℝ] Trace T E →L[ℝ] Trace T F := by
  let L : Trace T (E →L[ℝ] F) →ₗ[ℝ] Trace T E →ₗ[ℝ] Trace T F :=
    { toFun := fun A =>
        { toFun := traceClmApplication A
          map_add' := fun u v => ContinuousMap.ext (fun t => map_add (A t) (u t) (v t))
          map_smul' := fun c u => ContinuousMap.ext (fun t => map_smul (A t) c (u t)) }
      map_add' := by
        intro A B
        apply LinearMap.ext
        intro u
        apply ContinuousMap.ext
        intro t
        rfl
      map_smul' := by
        intro c A
        apply LinearMap.ext
        intro u
        apply ContinuousMap.ext
        intro t
        rfl }
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := Trace T (E →L[ℝ] F)) (F := Trace T E) (G := Trace T F) L 1 ?_
  intro A u
  rw [one_mul]
  change ‖traceClmApplication A u‖ ≤ ‖A‖*‖u‖
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
  intro t
  exact ((A t).le_opNorm (u t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

theorem traceClmApply_apply {T : ℝ} (A : Trace T (E →L[ℝ] F)) (u : Trace T E) (t : Icc (0:ℝ) T) :
    traceClmApply T A u t = A t (u t) := rfl

end ChaplyginBlowup.TimeSobolev
