import ChaplyginBlowup.OuterSpatialL2Tail
import ChaplyginBlowup.SeedCorrectedInitialSobolev
import ChaplyginBlowup.SobolevOrderReduction
import ChaplyginBlowup.SobolevWeightedTransformLimit

/-! The initial-data sum of Proposition 6.6 estimates the same pointwise
limit which is used for the cutoff in Section 7. The individual fields can
have a nonzero constant background. -/

noncomputable section
open Filter MeasureTheory Finset
open scoped Topology FourierTransform
namespace ChaplyginBlowup.Sobolev

/-- Sum the physical initial increments and identify the resulting weighted
Fourier norm on the specified limit. The bound is the original sum of the
individual costs, also when the output uses a smaller real Sobolev order. -/
theorem hasNormAtMost_of_pointwise_initial_fourier_sum
    {s p : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (u : ℕ → Space → ℝ) (v : Space → ℝ)
    (U G : ℕ → SpatialL2) (rep : ∀ n, (U n : Space → ℂ) =ᵐ[volume]
      fun x => ((u (n+1) x-u n x : ℝ) : ℂ))
    (weighted : ∀ n, IsWeightedTransform p (U n) (G n))
    {b : ℕ → ℝ} (sum : Summable b) (cost : ∀ n, ‖G n‖ ≤ b n)
    (converges : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    HasNormAtMost s (fun x => v x-u 0 x) (∑' n, b n) := by
  have non (n : ℕ) : 0 ≤ b n := (norm_nonneg _).trans (cost n)
  obtain ⟨V,hV,physical,_⟩ := Acoustic.exists_spatialL2_difference_of_summable_increments
    (fun n x => (u n x : ℂ)) (fun x => (v x : ℂ)) U
    (fun n => by simpa only [Complex.ofReal_sub] using rep n)
    sum (fun n => ((weighted n).physical_norm_le (hs.trans hsp)).trans (cost n))
    (converges.mono fun x h => (Complex.continuous_ofReal.tendsto _).comp h)
  have partialTransform (n : ℕ) : IsWeightedTransform p (∑ i ∈ range n, U i) (∑ i ∈ range n, G i) := by
    have fourier : 𝓕 (∑ i ∈ range n, U i) = ∑ i ∈ range n, 𝓕 (U i) :=
      map_sum (FourierTransform.fourierCLM ℂ SpatialL2) U (range n)
    rw [IsWeightedTransform,fourier]
    filter_upwards [Lp.coeFn_fun_finsetSum (range n) G,
      Lp.coeFn_fun_finsetSum (range n) (fun i => 𝓕 (U i)),ae_all_iff.mpr weighted] with x hG hU hweight
    rw [hG,hU]
    change (∑ i ∈ range n, G i x) = weight p x • ∑ i ∈ range n, (𝓕 (U i)) x
    rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => hweight i
  have cap (n : ℕ) : ‖∑ i ∈ range n, G i‖ ≤ ∑' i, b i :=
    (norm_sum_le _ _).trans ((sum_le_sum fun i _ => cost i).trans (sum.sum_le_tsum _ fun i _ => non i))
  obtain ⟨g,high,within⟩ := exists_weightedTransform_of_bounded_approximants (tsum_nonneg non)
    physical partialTransform (.of_forall cap)
  obtain ⟨g',low,lower⟩ := high.exists_lower_norm_le hsp
  exact ⟨V,g',by simpa only [Complex.ofReal_sub] using hV,low,lower.trans within⟩

end ChaplyginBlowup.Sobolev
