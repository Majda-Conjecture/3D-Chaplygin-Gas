import ChaplyginBlowup.SeedRadialBaseCutoff
import ChaplyginBlowup.SeedPreparedTrace
import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.SpatialWeakDerivative

/-! The actual Cauchy perturbation of the compact base field and
its scaled time derivative imposed by the equation at t=0. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

def seedBaseCauchyPerturbation (μ X : ℝ) (x : Space) : AcousticFibre :=
  energyPairMap (0,μ • seedBaseField X x)

theorem seedBaseCauchyPerturbation_contDiff (μ X : ℝ) :
    ContDiff ℝ ∞ (seedBaseCauchyPerturbation μ X) :=
  energyPairMap.contDiff.comp (contDiff_const.prodMk ((seedBaseField_contDiff X).const_smul μ))

theorem seedBaseCauchyPerturbation_compactSupport (μ X : ℝ) :
    HasCompactSupport (seedBaseCauchyPerturbation μ X) := by
  refine (seedBaseField_compactSupport X).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
  intro x hx
  by_contra h
  have hv : seedBaseField X x = 0 := by
    by_contra hne
    exact h hne
  apply hx
  rw [seedBaseCauchyPerturbation,hv,smul_zero]
  exact energyPairMap.map_zero

theorem seedBaseCauchyPerturbation_memLp (μ X : ℝ) :
    MemLp (seedBaseCauchyPerturbation μ X) 2 (volume : Measure Space) :=
  (seedBaseCauchyPerturbation_contDiff μ X).continuous.memLp_of_hasCompactSupport
    (seedBaseCauchyPerturbation_compactSupport μ X)

def seedBaseCauchyL2 (μ X : ℝ) : HilbertSpatialL2 AcousticFibre :=
  (seedBaseCauchyPerturbation_memLp μ X).toLp (seedBaseCauchyPerturbation μ X)

theorem seedBaseCauchyL2_ae (μ X : ℝ) :
    (seedBaseCauchyL2 μ X : Space → AcousticFibre) =ᵐ[volume] seedBaseCauchyPerturbation μ X :=
  (seedBaseCauchyPerturbation_memLp μ X).coeFn_toLp

theorem seedBase_scaled_timeDerivative_at_zero {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {μ X : ℝ} (hμ : μ ≠ 0) (hSol : ∀ x, soundResidual v c (0,x) = 0)
    (hv₀ : ∀ x, v (0,x) = μ • seedBaseField X x) (hc₀ : ∀ x, c (0,x) = 1)
    {x : Space} (hv : DifferentiableAt ℝ v (0,x)) (hc : DifferentiableAt ℝ c (0,x)) :
    μ⁻¹ • fderiv ℝ (soundPerturbation v c) (0,x) (1,0) =
      energyPairMap (0,-μ • fderiv ℝ (seedBaseField X) x (seedBaseField X x)) := by
  obtain ⟨hV,hC⟩ := prepared_trace_time_derivative
    ((seedBaseField_contDiff X).differentiable (by simp)) hSol hv₀ hc₀
    (seedBaseField_divergence X) hv hc
  have hD := (energyPairMap.hasFDerivAt.comp (0,x)
    ((hc.hasFDerivAt.sub_const (1:ℝ)).prodMk hv.hasFDerivAt)).fderiv
  change fderiv ℝ c (0,x) (1,0) = 0 at hC
  rw [show fderiv ℝ (soundPerturbation v c) (0,x) = _ from hD,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,hV,hC,← map_smul]
  congr 1
  simp only [Prod.smul_mk,smul_zero,smul_smul]
  have h : μ⁻¹*(-μ^2) = -μ := by field_simp
  rw [h]

end ChaplyginBlowup.Seed
