import ChaplyginBlowup.Helmholtz
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Tactic

/-! Apply the three-dimensional Sobolev inequality first to smooth compactly supported functions to fix the L⁶ representative of the potential. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Distributions NNReal ENNReal ContDiff

namespace ChaplyginBlowup.Helmholtz

abbrev ScalarTest := 𝓓((⊤ : Opens Space), ℝ)
abbrev Potential := Lp ℝ 6 (volume : Measure Space)

instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

variable (μ : Measure Space) [IsLocallyFiniteMeasure μ]

def testValue : ScalarTest →ₗ[ℝ] Potential where
  toFun φ := (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def testGradient : ScalarTest →ₗ[ℝ] Fields μ where
  toFun φ := (gradient_memLp (μ := μ) φ.contDiff φ.hasCompactSupport).toLp (gradient φ)
  map_add' φ ψ := by
    apply Lp.ext
    let h (f : ScalarTest) := gradient_memLp (μ := μ) f.contDiff f.hasCompactSupport
    filter_upwards [(h (φ+ψ)).coeFn_toLp, (h φ).coeFn_toLp, (h ψ).coeFn_toLp,
      Lp.coeFn_add ((h φ).toLp _) ((h ψ).toLp _)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    change (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ ((φ : Space → ℝ) + ψ) x) = _
    rw [fderiv_add (φ.contDiff.differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) x), map_add]
    rfl
  map_smul' a φ := by
    apply Lp.ext
    let h (f : ScalarTest) := gradient_memLp (μ := μ) f.contDiff f.hasCompactSupport
    filter_upwards [(h (a • φ)).coeFn_toLp, (h φ).coeFn_toLp,
      Lp.coeFn_smul a ((h φ).toLp _)] with x h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₁, h₃, Pi.smul_apply, h₂]
    change (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (a • (φ : Space → ℝ)) x) = _
    rw [fderiv_const_smul (φ.contDiff.differentiable (by simp) x) a, map_smul]
    rfl

theorem testGradient_ae (φ : ScalarTest) : (testGradient μ φ : Space → Space) =ᵐ[μ] gradient φ :=
  (gradient_memLp φ.contDiff φ.hasCompactSupport).coeFn_toLp

theorem testGradients_eq_range : testGradients μ = Set.range (testGradient μ) := by
  ext p
  constructor
  · rintro ⟨φ, hs, hc, h⟩
    let ψ : ScalarTest := ⟨φ, hs, hc, fun _ _ => trivial⟩
    exact ⟨ψ, Lp.ext ((testGradient_ae μ ψ).trans h.symm)⟩
  · rintro ⟨ψ,rfl⟩
    exact ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,testGradient_ae μ ψ⟩

theorem volume_le_massMeasure {ρ : Space → ℝ} {m : ℝ} (hm : 0 < m)
    (hb : ∀ x, m ≤ ρ x) :
    ∃ k : ℝ≥0, (volume : Measure Space) ≤ (k : ℝ≥0∞) • massMeasure ρ := by
  let k : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm.le⟩
  refine ⟨k, ?_⟩
  rw [massMeasure, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure Space))]
  apply withDensity_mono
  filter_upwards with x
  change 1 ≤ (k : ℝ≥0∞) * ENNReal.ofReal (ρ x)
  have hk : (k : ℝ≥0∞) = ENNReal.ofReal (m⁻¹) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hm.le)]
    rfl
  rw [hk, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hm).mpr (by simpa using hb x))

theorem test_sobolev_bound (k : ℝ≥0) (hk : (volume : Measure Space) ≤ (k : ℝ≥0∞) • μ) :
    ∃ C : ℝ≥0, ∀ φ : ScalarTest, ‖testValue φ‖ ≤ C * ‖testGradient μ φ‖ := by
  let D := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2
  let C := D * k^(1/2 : ℝ)
  refine ⟨C, ?_⟩
  intro φ
  have hdim : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have hSob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Space)
    (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    (by norm_num) (by rw [hdim]; norm_num) (by rw [hdim]; norm_num)
  have hder : eLpNorm (fderiv ℝ (φ : Space → ℝ)) 2 volume = eLpNorm (gradient φ) 2 volume :=
    eLpNorm_congr_norm_ae (Eventually.of_forall (fun x => ((InnerProductSpace.toDual ℝ Space).symm.norm_map _).symm))
  have hcomparison := eLpNorm_mono_measure (p := 2) (gradient φ) hk
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num)] at hcomparison
  have hbound : eLpNorm φ 6 volume ≤ (C : ℝ≥0∞) * eLpNorm (gradient φ) 2 μ := by
    change eLpNorm φ 6 volume ≤ (D : ℝ≥0∞) * eLpNorm (fderiv ℝ (φ : Space → ℝ)) 2 volume at hSob
    rw [hder] at hSob
    have hcomp : eLpNorm (gradient φ) 2 volume ≤ (k : ℝ≥0∞)^(1/2 : ℝ) * eLpNorm (gradient φ) 2 μ := by
      convert hcomparison using 1
      norm_num [smul_eq_mul]
    calc
      _ ≤ _ := hSob
      _ ≤ (D : ℝ≥0∞) * ((k : ℝ≥0∞)^(1/2 : ℝ) * eLpNorm (gradient φ) 2 μ) :=
        mul_le_mul_right hcomp _
      _ = _ := by simp [C, ← mul_assoc, ENNReal.coe_rpow_of_nonneg]
  have hfin := (gradient_memLp (μ := μ) φ.contDiff φ.hasCompactSupport).2.ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hbound
  change ‖(φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport :
    MemLp φ 6 volume).toLp φ‖ ≤ (C : ℝ) *
    ‖(gradient_memLp (μ := μ) φ.contDiff φ.hasCompactSupport).toLp (gradient φ)‖
  rw [Lp.norm_toLp, Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using hreal

end ChaplyginBlowup.Helmholtz
