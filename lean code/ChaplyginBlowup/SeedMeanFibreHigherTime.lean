import ChaplyginBlowup.SeedMeanTimeBudgetPolynomial
import ChaplyginBlowup.SeedMeanSourcePositiveTime
import ChaplyginBlowup.SeedMeanFibreTimeGrades
import ChaplyginBlowup.SeedGevreySpatialShift

/-! A single polynomial budget for all the prescribed positive time orders
of the actual Hilbert-space mean force, for use in the mean equation. -/
noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem meanFibre_uniform_positive_time (k n : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H T p R μ : ℝ}, 1 ≤ H → 0 < T → 0 < p → 0 ≤ R → 0 ≤ μ → μ ≤ 1 →
      ∀ (t : Icc (0:ℝ) T) (m : SpaceTime → Space) (V : ℕ → SoundProfile) (F : SpaceTime → SoundState),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ m S → (∀ j ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (V j) (S ×ˢ univ)) →
      EqOn F (fun z => -averageOf p (fun β => profileKnownForce k (m z) V (z,β)+
        (⟪m z,(V k (z,β)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,β)).fst,0))) O →
      (∀ θ ∈ Icc 0 p, MeanSourceTimeInputs T μ H R k n t m V θ) →
      ∀ q, 0 < q → q ≤ n → SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) q (t,x))
        ((C*H^4)*μ^3) (2*(2*R)) := by
  let e := ‖soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)‖+
    ‖soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)‖
  let b := ∑ q ∈ range (n+1), |meanProfileTimeBudget k q 1|
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  refine ⟨1+e*b,by positivity,?_⟩
  intro H T p R μ hH hT hp hR hμ hu t m V F S O hF hm reg eq lo q hq hqn
  have gr := meanSource_positive_time k q hk hq hH hT hp hR hμ hu t m V F hF hm reg eq
    (fun θ hθ j hj => lo θ hθ j (hj.trans hqn))
  have fibre := meanFibre_time_grade_of_components hT q t F hF gr.1 gr.2
  let M := meanProfileTimeBudget k q H
  have eqb : ‖soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)‖*(M*μ^3)+
      ‖soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)‖*(M*μ^3) = (e*M)*μ^3 := by
    dsimp only [e]; ring
  rw [eqb] at fibre
  have m₀ : 0 ≤ M := by
    have hf := (profileFastProduct_positive_time q hq (zero_le_one.trans hH)).1
    dsimp only [M,meanProfileTimeBudget]; positivity
  have bq : meanProfileTimeBudget k q 1 ≤ b := (le_abs_self _).trans
    (single_le_sum (f := fun j => |meanProfileTimeBudget k j 1|) (fun j _ => abs_nonneg _) (mem_range.mpr (by omega)))
  have m₁ : M ≤ b*H^4 := (meanProfileTimeBudget_le_quartic k q hH).trans
    (mul_le_mul_of_nonneg_right bq (by positivity))
  have size : e*M ≤ (1+e*b)*H^4 := by
    calc
      _ ≤ e*(b*H^4) := mul_le_mul_of_nonneg_left m₁ he
      _ = (e*b)*H^4 := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact spatialGevreyL2_mono (mul_nonneg (mul_nonneg he m₀) (pow_nonneg hμ _)) (by positivity)
    (mul_le_mul_of_nonneg_right size (pow_nonneg hμ _)) le_rfl fibre

end ChaplyginBlowup.Seed
