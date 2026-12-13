import ChaplyginBlowup.AcousticCutoffGradientTrace
import ChaplyginBlowup.AcousticMollifiedCutoffGradient
import ChaplyginBlowup.SpatialMollifiedContinuousTrace
import ChaplyginBlowup.SpatialMollifierRepresentative

/-! Uniform-in-time spatial approximation of the actual cutoff kinetic
trace, including its physical weak gradient. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 3000000 in
/-- Fix the cutoff traces once. The actual spatial convolution of the
pressure and the physical gradient of the convolved potential are the
same paths that converge uniformly in L² on the original closed slab. -/
theorem exists_spatialMollified_cutoffKineticTraces {T : ℝ} (P : Trace T ScalarL2)
    (Ψ : Trace T Potential) (Q : Trace T SpatialL2)
    (hHom : ∀ t, (Ψ t,Q t) ∈ homogeneousSpace (volume : Measure Space))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) :
    ∃ Pχ Ψχ : Trace T ScalarL2, ∃ Qχ : Trace T SpatialL2,
      (∀ t : Icc (0:ℝ) T,
        ((Pχ t : Space → ℝ) =ᵐ[volume] fun x => χ x*P t x) ∧
        ((Ψχ t : Space → ℝ) =ᵐ[volume] fun x => χ x*Ψ t x) ∧
        ((Qχ t : Space → Space) =ᵐ[volume] fun x => χ x • Q t x+Ψ t x • gradient χ x)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ tsupport χ → Pχ t x = 0 ∧ Ψχ t x = 0) ∧
      (∀ n (t : Icc (0:ℝ) T),
        ((spatialMollifiedTrace n Pχ t : Space → ℝ) =ᵐ[volume] spatialConvolution (spatialSmoothingTest n) (Pχ t)) ∧
        ((spatialMollifiedTrace n Qχ t : Space → Space) =ᵐ[volume]
          gradient (spatialConvolution (spatialSmoothingTest n) (Ψχ t)))) ∧
      Tendsto (fun n => spatialMollifiedTrace n Pχ) atTop (𝓝 Pχ) ∧
      Tendsto (fun n => spatialMollifiedTrace n Qχ) atTop (𝓝 Qχ) := by
  obtain ⟨Pχ,Ψχ,hP,hΨ,hSupport⟩ := exists_closed_acousticCutoffTraces P Ψ hχ.continuous hK
  obtain ⟨Qχ,hQ⟩ := exists_acoustic_cutoffGradientTrace Ψ Q hχ hK
  refine ⟨Pχ,Ψχ,Qχ,fun t => ⟨hP t,hΨ t,hQ t⟩,hSupport,?_,
    spatialMollifiedTrace_tendsto Pχ,spatialMollifiedTrace_tendsto Qχ⟩
  intro n t
  let κ := spatialSmoothingTest n
  refine ⟨spatialMollifier_ae_spatialConvolution n (Pχ t),?_⟩
  have hg : Q t ∈ gradientSpace (volume : Measure Space) := by
    have hClosed : IsClosed {w : Potential × SpatialL2 | w.2 ∈ gradientSpace volume} :=
      (Submodule.isClosed_topologicalClosure _).preimage continuous_snd
    have hSubset : ((testValue.prod (testGradient volume)).range : Set (Potential × SpatialL2)) ⊆
        {w | w.2 ∈ gradientSpace volume} := by
      rintro _ ⟨φ,rfl⟩
      apply (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
      apply Submodule.subset_span
      rw [testGradients_eq_range]
      exact ⟨φ,rfl⟩
    exact closure_minimal hSubset hClosed (hHom t)
  let g : gradientSpace (volume : Measure Space) := ⟨Q t,hg⟩
  have hΨg : Ψ t = potentialOf g :=
    (unique_potential volume 1 (by simp) hg).unique (hHom t) (potentialOf_mem g)
  have hC : spatialConvolution κ (Ψχ t) =
      spatialConvolution κ (fun y => χ y*potentialOf g y) := by
    funext x
    apply integral_congr_ae
    filter_upwards [hΨ t] with y hy
    rw [hy,hΨg]
  have hQn : spatialConvolution κ (Qχ t) =
      spatialConvolution κ (fun y => χ y • g.val y+potentialOf g y • gradient χ y) := by
    funext x
    apply integral_congr_ae
    filter_upwards [hQ t] with y hy
    rw [hy,hΨg]
  have hG := gradient_spatialConvolution_cutoff_canonical κ hχ g
  change (spatialMollifier n (Qχ t) : Space → Space) =ᵐ[volume]
    gradient (spatialConvolution κ (Ψχ t))
  rw [hC,hG,← hQn]
  exact spatialMollifier_ae_spatialConvolution n (Qχ t)

end ChaplyginBlowup.Acoustic
