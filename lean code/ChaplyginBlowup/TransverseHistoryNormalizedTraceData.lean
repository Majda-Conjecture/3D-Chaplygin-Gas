import ChaplyginBlowup.TransverseHistoryGramTrace
import ChaplyginBlowup.ContinuousTimeTraceInverse
import ChaplyginBlowup.TimeTraceOperatorComposition
import ChaplyginBlowup.GramVelocityEquation
import ChaplyginBlowup.TimeProjectedMomentum

/-! The exact normalized generator and source are smooth closed time
traces, with the frame lower bound controlling the source transform. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 14000000 in
theorem exists_transverseHistory_normalizedTraceData
    {T Kf : ℝ} (hKf : 0 < Kf) {S : Set D} {n : ℕ∞ω}
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (f : D → Trace T F)
    (hQ : ContDiffOn ℝ n Q S) (hQ₁ : ContDiffOn ℝ n Q₁ S) (hf : ContDiffOn ℝ n f S)
    (hFiber : ∀ x ∈ S, ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q x t z‖) :
    ∃ (A : D → Trace T (E →L[ℝ] E)) (g : D → Trace T E),
      ContDiffOn ℝ n A S ∧ ContDiffOn ℝ n g S ∧
        ∀ x ∈ S,
          ‖A x‖ ≤ 2*Kf*‖Q₁ x‖ ∧ ‖g x‖ ≤ Kf*‖f x‖ ∧
          ∀ t : Icc (0:ℝ) T,
            let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
            A x t = -(2:ℝ) • P.comp (Q₁ x t) ∧ g x t = P (f x t) := by
  obtain ⟨G,hG,hGval⟩ := exists_transverseHistory_gramTrace Q hQ
  have hUnit (x : D) (hx : x ∈ S) (t : Icc (0:ℝ) T) :
      IsUnit (gramOperator (Q x t)) := by
    apply gramOperator_isUnit (Q x t) (inv_pos.mpr hKf)
    intro z
    rw [inv_mul_le_iff₀ hKf]
    exact hFiber x hx t z
  have hGUnit (x : D) (hx : x ∈ S) (t : Icc (0:ℝ) T) : IsUnit (G x t) := by
    rw [hGval]
    exact hUnit x hx t
  let N (x : D) := Ring.inverse (G x)
  have hN : ContDiffOn ℝ n N S := timeTrace_ringInverse_contDiffOn G hG hGUnit
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let lift := adj.compLeftContinuous ℝ (Icc (0:ℝ) T)
  let Qadj : D → Trace T (F →L[ℝ] E) := lift ∘ Q
  have hLift := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
    (E := Trace T (E →L[ℝ] F)) (F := Trace T (F →L[ℝ] E)) lift
  have hAdj : ContDiffOn ℝ n Qadj S := hLift.comp_contDiffOn hQ
  let P (x : D) := traceOperatorComp T (N x) (Qadj x)
  let A (x : D) := -(2:ℝ) • traceOperatorComp T (P x) (Q₁ x)
  let g (x : D) := traceClmApply T (P x) (f x)
  have hP : ContDiffOn ℝ n P S := contDiffOn_traceOperatorComp hN hAdj
  have hA : ContDiffOn ℝ n A S :=
    (contDiffOn_traceOperatorComp hP hQ₁).const_smul (-(2:ℝ))
  have hg : ContDiffOn ℝ n g S := contDiffOn_traceClmApply hP hf
  have hPval (x : D) (hx : x ∈ S) (t : Icc (0:ℝ) T) :
      P x t = (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint := by
    change ((Ring.inverse (G x)) t).comp (Q x t).adjoint = _
    rw [(timeTrace_isUnit_and_inverse_apply (G x) (hGUnit x hx)).2 t,hGval]
  refine ⟨A,g,hA,hg,?_⟩
  intro x hx
  have hPN (t : Icc (0:ℝ) T) : ‖P x t‖ ≤ Kf := by
    apply (P x t).opNorm_le_bound hKf.le
    intro z
    calc
      ‖P x t z‖ ≤ Kf*‖Q x t (P x t z)‖ := hFiber x hx t _
      _ ≤ Kf*‖z‖ := by
        rw [hPval x hx t]
        change Kf*‖gramProjection (Q x t) z‖ ≤ Kf*‖z‖
        exact mul_le_mul_of_nonneg_left (gramProjection_norm_le (Q x t) (hUnit x hx t) z) hKf.le
  have hAN : ‖A x‖ ≤ 2*Kf*‖Q₁ x‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg (Q₁ x)))).mpr
    intro t
    change ‖(-(2:ℝ)) • (P x t).comp (Q₁ x t)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((P x t).opNorm_comp_le (Q₁ x t) |>.trans
      (mul_le_mul (hPN t) ((Q₁ x).norm_coe_le_norm t) (norm_nonneg (Q₁ x t)) hKf.le)) (by norm_num)
  have hgN : ‖g x‖ ≤ Kf*‖f x‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hKf.le (norm_nonneg (f x)))).mpr
    intro t
    change ‖P x t (f x t)‖ ≤ _
    exact ((P x t).le_opNorm _).trans
      (mul_le_mul (hPN t) ((f x).norm_coe_le_norm t) (norm_nonneg (f x t)) hKf.le)
  refine ⟨hAN,hgN,fun t => ?_⟩
  change (-(2:ℝ) • (P x t).comp (Q₁ x t) = _) ∧ P x t (f x t) = _
  rw [hPval x hx t]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 12500000 in
theorem transverseHistory_projectedForce_eq_gram_normalizedTrace
    {T : ℝ} (hT : 0 ≤ T)
    (Q : Trace T (E →L[ℝ] F)) (f : Trace T F) (g : Trace T E)
    (U : TimeL2 T E →L[ℝ] TimeL2 T F)
    (hU : ∀ w : TimeL2 T E,
      (U w : ℝ → F) =ᵐ[timeMeasure T] fun t => (traceExtension hT Q t) (w t))
    (hUnit : ∀ t, IsUnit (gramOperator (Q t)))
    (hg : ∀ t, g t = (Ring.inverse (gramOperator (Q t))) ((Q t).adjoint (f t))) :
    U.adjoint (traceToLp hT f) = (U.adjoint.comp U) (traceToLp hT g) := by
  let q := traceExtension hT Q
  have hqc : ContinuousOn q (Icc 0 T) :=
    (Q.continuous.comp continuous_projIcc).continuousOn
  have hAdj := timeOperator_action_adjoint_ae q hqc U hU
  let g₂ := traceToLp hT g
  let f₂ := traceToLp hT f
  apply MeasureTheory.Lp.ext
  filter_upwards [hAdj f₂,hAdj (U g₂),hU g₂,traceToLp_ae hT f,traceToLp_ae hT g]
    with t h₁ h₂ h₃ h₄ h₅
  change U.adjoint f₂ t = U.adjoint (U g₂) t
  change f₂ t = traceExtension hT f t at h₄
  change g₂ t = traceExtension hT g t at h₅
  change U g₂ t = q t (g₂ t) at h₃
  rw [h₁,h₂,h₃,h₄,h₅]
  let s := projIcc 0 T hT t
  change (Q s).adjoint (f s) = gramOperator (Q s) (g s)
  rw [hg]
  exact (congrArg (fun A : E →L[ℝ] E => A ((Q s).adjoint (f s)))
    (Ring.mul_inverse_cancel _ (hUnit s))).symm

end ChaplyginBlowup.Ray
