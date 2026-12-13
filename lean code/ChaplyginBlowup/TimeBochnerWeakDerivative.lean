import ChaplyginBlowup.TimeSobolevWeak
import ChaplyginBlowup.L2BochnerPairing
import ChaplyginBlowup.LagrangianVelocityBochner
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! From scalar tensor tests on spacetime to the actual Bochner (H¹) graph. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open ChaplyginBlowup.Acoustic (SpaceTime)

abbrev SpatialL2 := Lp Space 2 (volume : Measure Space)

/-- It suffices to verify the weak derivative identity on scalar time tests
and compactly supported smooth spatial tests. -/
theorem l2Slice_mem_H1_of_tensor_test {T : ℝ} (hT : 0 < T)
    {f F : SpaceTime → Space}
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hF : MemLp F 2 ((timeMeasure T).prod (volume : Measure Space)))
    (h : ∀ (φ : 𝓓(timeInterior T, ℝ)) (e : SpatialL2),
      (∃ ψ : Space → Space, (e : Space → Space) =ᵐ[volume] ψ ∧
        HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ) →
      Integrable (fun z : SpaceTime => deriv (φ : ℝ → ℝ) z.1 * ⟪f z, e z.2⟫)
        ((timeMeasure T).prod (volume : Measure Space)) ∧
      Integrable (fun z : SpaceTime => φ z.1 * ⟪F z, e z.2⟫)
        ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∫ z : SpaceTime, deriv (φ : ℝ → ℝ) z.1 * ⟪f z, e z.2⟫
        ∂(timeMeasure T).prod (volume : Measure Space)) +
      (∫ z : SpaceTime, φ z.1 * ⟪F z, e z.2⟫
        ∂(timeMeasure T).prod (volume : Measure Space)) = 0) :
    ∃ u v : TimeL2 T SpatialL2,
      (u : ℝ → SpatialL2) =ᵐ[timeMeasure T] l2Slice volume f ∧
      (v : ℝ → SpatialL2) =ᵐ[timeMeasure T] l2Slice volume F ∧
      WithLp.toLp 2 (u, v) ∈ H1 (E := SpatialL2) T := by
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  let u := (l2Slice_energy hf).1.toLp (l2Slice volume f)
  let v := (l2Slice_energy hF).1.toLp (l2Slice volume F)
  have hu := (l2Slice_energy hf).1.coeFn_toLp
  have hv := (l2Slice_energy hF).1.coeFn_toLp
  refine ⟨u, v, hu, hv, mem_H1_of_weak_time_test hT u v ?_⟩
  intro φ
  let a : ℝ → ℝ := deriv (φ : ℝ → ℝ)
  let Z := (∫ t, a t • u t ∂timeMeasure T) + ∫ t, φ t • v t ∂timeMeasure T
  have hac : Continuous a :=
    (φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).continuous_deriv_one
  have ha : MemLp a ∞ (timeMeasure T) :=
    hac.memLp_of_hasCompactSupport φ.hasCompactSupport.deriv
  have hb : MemLp (φ : ℝ → ℝ) ∞ (timeMeasure T) :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have huI : Integrable (u : ℝ → SpatialL2) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num))
  have hvI : Integrable (v : ℝ → SpatialL2) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent (by norm_num))
  have hAu : Integrable (fun t => a t • u t) (timeMeasure T) := huI.smul_of_top_right ha
  have hBv : Integrable (fun t => φ t • v t) (timeMeasure T) := hvI.smul_of_top_right hb
  let S := {e : SpatialL2 | ∃ ψ : Space → Space, (e : Space → Space) =ᵐ[volume] ψ ∧
        HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ}
  have hdense : Dense S := Lp.dense_hasCompactSupport_contDiff (p := 2) ENNReal.ofNat_ne_top
  have hClosed : IsClosed {e : SpatialL2 | ⟪e, Z⟫ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : S ⊆ {e : SpatialL2 | ⟪e, Z⟫ = 0} := by
    intro e he
    obtain ⟨hi1, hi2, hSum⟩ := h φ e he
    have h1 := l2Slice_integral_inner hf e a hi1
    have h2 := l2Slice_integral_inner hF e (φ : ℝ → ℝ) hi2
    have h1' : (∫ t, a t * ⟪l2Slice volume f t, e⟫ ∂timeMeasure T) =
        ∫ t, ⟪e, a t • u t⟫ ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [hu] with t ht
      change u t = l2Slice volume f t at ht
      rw [real_inner_smul_right, ht, real_inner_comm]
    have h2' : (∫ t, φ t * ⟪l2Slice volume F t, e⟫ ∂timeMeasure T) =
        ∫ t, ⟪e, φ t • v t⟫ ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [hv] with t ht
      change v t = l2Slice volume F t at ht
      rw [real_inner_smul_right, ht, real_inner_comm]
    rw [h1, h2, h1', h2', integral_inner hAu, integral_inner hBv] at hSum
    change ⟪e, Z⟫ = 0
    dsimp only [Z]
    rwa [inner_add_right]
  have hZ := closure_minimal hsub hClosed (hdense Z)
  change ⟪Z,Z⟫ = 0 at hZ
  exact inner_self_eq_zero.mp hZ

end ChaplyginBlowup.TimeSobolev
