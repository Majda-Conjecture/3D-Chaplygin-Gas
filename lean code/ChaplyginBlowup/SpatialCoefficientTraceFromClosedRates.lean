import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform bounds on the actual closed time rates give continuous
bounded spatial traces of the same ordered derivatives. -/

noncomputable section

open Set
open scoped ContDiff BoundedContinuousFunction NNReal
namespace ChaplyginBlowup.Acoustic

theorem hasContinuousBoundedSpatialDerivativesTo_of_closed_word_rates
    {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (u : ℝ → Space → E) (hu : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (u t))
    (hRates : ∀ l : List Space, l.length ≤ n →
      ∃ M : ℝ, ∃ K : ℝ≥0, ∃ r : ℝ → Space → E,
        (∀ (t : Icc (0:ℝ) T) x, ‖orderedDerivative l (u t) x‖ ≤ M) ∧
        (∀ (t : Icc (0:ℝ) T) x, ‖r t x‖ ≤ K) ∧
        ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => orderedDerivative l (u s) x)
          (r t x) (Icc 0 T) (t:ℝ)) :
    HasContinuousBoundedSpatialDerivativesTo n (fun (t : Icc (0:ℝ) T) x => u t x) := by
  intro l hl
  obtain ⟨M,K,r,hVal,hR,hRate⟩ := hRates l hl
  let I := Icc (0:ℝ) T
  let g (t : ℝ) := orderedDerivative l (u t)
  have hG (t : I) : Continuous (g t) :=
    continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hu t).contDiffOn).continuousOn
  let G (t : I) := BoundedContinuousFunction.ofNormedAddCommGroup (g t) (hG t) M (hVal t)
  have hLip : LipschitzWith K G := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖g t x-g s x‖ ≤ (K:ℝ)*dist (t:ℝ) (s:ℝ)
    have hRate' (q : ℝ) (hq : q ∈ I) : HasDerivWithinAt (fun p => g p x) (r q x) I q :=
      hRate ⟨q,hq⟩ x
    have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hRate' (fun q hq => hR ⟨q,hq⟩ x) s.property t.property
    simpa only [dist_eq_norm] using h
  exact ⟨G,hLip.continuous,fun _ _ => rfl⟩

end ChaplyginBlowup.Acoustic
