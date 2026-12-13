import ChaplyginBlowup.SeedWeightedStateClass
import ChaplyginBlowup.DerivativeWeight

/-! The fixed one-order shift when a flow displacement is replaced by
its spatial Jacobian. The equality of the multilinear operator norms
also transfers the genuine weighted L² membership. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

theorem weighted_spatial_gradient_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R M : ℝ} {F : Space → E} (reg : ContDiff ℝ ∞ F) (m : ℕ) :
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let J := iteratedFDeriv ℝ (m+1) F
    let D := iteratedFDeriv ℝ m (fderiv ℝ F)
    (MemLp J 2 ν ∧ lpNorm J 2 ν ≤ M ∧ ∀ x, conjugatingWeight a R x*‖J x‖ ≤ M) →
    MemLp D 2 ν ∧ lpNorm D 2 ν ≤ M ∧ ∀ x, conjugatingWeight a R x*‖D x‖ ≤ M := by
  intro ν J D data
  have hSmooth : ContDiff ℝ ∞ (fderiv ℝ F) := reg.fderiv_right (m := ∞) (by simp)
  have hMeas : AEStronglyMeasurable D ν := (contDiff_infty.mp hSmooth m).continuous_iteratedFDeriv'.aestronglyMeasurable
  have compare (x : Space) : ‖D x‖ = ‖J x‖ := norm_iteratedFDeriv_fderiv
  refine ⟨data.1.of_le hMeas (Eventually.of_forall fun x => (compare x).le),?_,?_⟩
  · exact ((lpNorm_mono_real data.1.norm (fun x => (compare x).le)).trans_eq (lpNorm_norm data.1.1 2)).trans data.2.1
  · intro x
    rw [compare x]
    exact data.2.2 x

/-- Pay a single spatial shift uniformly for every derivative order. -/
theorem exists_spatial_gradient_shift_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ (A K : ℝ), 0 ≤ A → 1 ≤ K →
      ∀ (m : ℕ), weight (m+1) A K ≤
        K*Real.exp (C*(1+A)*(2:ℝ)^16)*weight m (A+(1+A)) K := by
  obtain ⟨C,pos,shift⟩ := lemma_3_4
  refine ⟨C,pos,?_⟩
  intro A K nonA oneK m
  simpa only [zero_mul,Real.exp_zero,one_mul,add_zero,inv_one,one_pow,pow_one,Nat.cast_one,
    mul_one,one_add_one_eq_two] using (shift m 1 A 0 K 1 nonA le_rfl oneK zero_lt_one le_rfl).1

end ChaplyginBlowup.Seed
