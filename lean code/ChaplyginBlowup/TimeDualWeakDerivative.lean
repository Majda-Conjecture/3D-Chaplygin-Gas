import ChaplyginBlowup.TimeSobolevWeak
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The derivative read from the dual weak equation on the actual zero-endpoint graph. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem inner_scalarTest {T : ℝ} (f : ℝ → ℝ) (hf : MemLp f ∞ (timeMeasure T))
    (p q : TimeL2 T E) (e : E) (h : (q : ℝ → E) =ᵐ[timeMeasure T] fun t => f t • e) :
    ⟪p, q⟫ = ⟪e, ∫ t, f t • p t ∂timeMeasure T⟫ := by
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  have hIp : Integrable (p : ℝ → E) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp p).mono_exponent (by norm_num))
  have hI : Integrable (fun t => f t • p t) (timeMeasure T) := hIp.smul_of_top_right hf
  rw [L2.inner_def, ← integral_inner hI]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  change ⟪p t, q t⟫ = ⟪e, f t • p t⟫
  rw [ht, real_inner_smul_right, real_inner_smul_right, real_inner_comm (p t) e]

set_option maxHeartbeats 650000 in
/-- A weak identity against zero-endpoint test paths identifies the genuine
(L²) derivative without any regularity assumption on the two fields. -/
theorem mem_H1_of_dual_zero_endpoint_test {T : ℝ} (hT : 0 < T) (p q : TimeL2 T E)
    (h : ∀ w : Graph T E, w ∈ H10 (E := E) T → ⟪p, w.snd⟫ + ⟪q, w.fst⟫ = 0) :
    WithLp.toLp 2 (p, q) ∈ H1 (E := E) T := by
  apply mem_H1_of_weak_time_test hT p q
  intro φ
  apply ext_inner_left ℝ
  intro e
  simp only [inner_add_right, inner_zero_right]
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let ψ : 𝓓(timeInterior T, E) := TestFunction.postcompCLM L φ
  let θ := testGraph T ψ
  have hθ : θ ∈ H10 (E := E) T := (testGraph (E := E) T).range.le_topologicalClosure ⟨ψ, rfl⟩
  have heval (t : ℝ) : ψ t = φ t • e := rfl
  have hderiv (t : ℝ) : deriv (ψ : ℝ → E) t = deriv (φ : ℝ → ℝ) t • e :=
    (L.hasFDerivAt.comp_hasDerivAt t ((φ.contDiff.differentiable (by simp)) t).hasDerivAt).deriv
  have hValue : (θ.fst : ℝ → E) =ᵐ[timeMeasure T] fun t => φ t • e :=
    (smoothGraph_fst_ae T (testPath T ψ)).mono fun t ht => ht.trans (heval t)
  have hDerivative : (θ.snd : ℝ → E) =ᵐ[timeMeasure T] fun t => deriv (φ : ℝ → ℝ) t • e :=
    (smoothGraph_snd_ae T (testPath T ψ)).mono fun t ht => ht.trans (hderiv t)
  have hφ₀ : MemLp (φ : ℝ → ℝ) ∞ (timeMeasure T) :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hφ₁ : MemLp (deriv (φ : ℝ → ℝ)) ∞ (timeMeasure T) :=
    (φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).continuous_deriv_one.memLp_of_hasCompactSupport
      φ.hasCompactSupport.deriv
  have hp := inner_scalarTest _ hφ₁ p θ.snd e hDerivative
  have hq := inner_scalarTest _ hφ₀ q θ.fst e hValue
  rw [← hp, ← hq]
  exact h θ hθ

end ChaplyginBlowup.TimeSobolev
