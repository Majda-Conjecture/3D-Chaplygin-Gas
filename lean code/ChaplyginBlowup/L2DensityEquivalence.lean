import ChaplyginBlowup.LagrangianNormalisedInverse
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Exact Hilbert-space change of density on a single slice. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {w : α → ℝ}

private abbrev DensityL2 (μ : Measure α) (w : α → ℝ) (E : Type*)
    [NormedAddCommGroup E] := Lp E 2 (μ.withDensity (ENNReal.ofReal ∘ w))

private theorem norm_L2_sq {ν : Measure α} (f : Lp E 2 ν) :
    ‖f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

set_option maxHeartbeats 1800000 in
/-- Square-root multiplication is a surjective real linear isometry from
the actual positive-density Hilbert space to the original measure. -/
theorem exists_sqrtDensityL2Equiv (hm : AEMeasurable w μ) (hw : ∀ᵐ a ∂μ, 0 < w a) :
    ∃ L : DensityL2 μ w E ≃ₗᵢ[ℝ] Lp E 2 μ,
      ∀ f : DensityL2 μ w E, ∀ᵐ a ∂μ, L f a = Real.sqrt (w a) • f a := by
  let ν := μ.withDensity (ENNReal.ofReal ∘ w)
  have hac : μ ≪ ν :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp_aemeasurable hm)
      (hw.mono fun a ha => (ENNReal.ofReal_pos.mpr ha).ne')
  let m (f : Lp E 2 ν) (a : α) := Real.sqrt (w a) • f a
  let hM (f : Lp E 2 ν) : MemLp (m f) 2 μ := (memLp_sqrt_density_energy hm hw (Lp.memLp f)).1
  let S (f : Lp E 2 ν) := (hM f).toLp (m f)
  have hS (f : Lp E 2 ν) : (S f : α → E) =ᵐ[μ] m f := (hM f).coeFn_toLp
  let L : Lp E 2 ν →ₗᵢ[ℝ] Lp E 2 μ :=
    { toFun := S
      map_add' := by
        intro f g
        change S (f + g) = S f + S g
        apply Lp.ext
        filter_upwards [hS (f + g), hS f, hS g, hac.ae_le (Lp.coeFn_add f g), Lp.coeFn_add (S f) (S g)]
          with a hab ha hb h₁ h₂
        change (f + g) a = f a + g a at h₁
        change (S f + S g) a = S f a + S g a at h₂
        rw [hab,h₂,ha,hb]
        simp only [m,h₁,smul_add]
      map_smul' := by
        intro k f
        change S (k • f) = k • S f
        apply Lp.ext
        filter_upwards [hS (k • f), hS f, hac.ae_le (Lp.coeFn_smul k f), Lp.coeFn_smul k (S f)]
          with a ha hb h₁ h₂
        change (k • f) a = k • f a at h₁
        change (k • S f) a = k • S f a at h₂
        rw [ha,h₂,hb]
        simp only [m,h₁,smul_comm (Real.sqrt (w a))]
      norm_map' := by
        intro f
        change ‖S f‖ = ‖f‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [norm_L2_sq (S f), norm_L2_sq f]
        exact (integral_congr_ae ((hS f).mono fun _ h => congrArg (fun x : E => ‖x‖ ^ 2) h)).trans
          (memLp_sqrt_density_energy hm hw (Lp.memLp f)).2 }
  have hL : Function.Surjective L := by
    intro g
    let f (a : α) := (Real.sqrt (w a))⁻¹ • g a
    have hf : MemLp f 2 ν := memLp_inv_sqrt_density hm hw (Lp.memLp g)
    refine ⟨hf.toLp f, Lp.ext ?_⟩
    filter_upwards [hS (hf.toLp f), hac.ae_le hf.coeFn_toLp, hw] with a h h' ha
    change S (hf.toLp f) a = g a
    rw [h]
    change Real.sqrt (w a) • hf.toLp f a = g a
    rw [h', show f a = (Real.sqrt (w a))⁻¹ • g a from rfl,
      smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_smul]
  exact ⟨LinearIsometryEquiv.ofSurjective L hL, hS⟩

end ChaplyginBlowup
