import ChaplyginBlowup.TransverseActualTimeStepWeight
import Mathlib.Data.Nat.Choose.Sum

/-! Iterate the manuscript time recurrence up to a prescribed grade.
The coefficient and source are used only through one fewer time
derivative than the final amplitude, at the same spatial order. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev DerivativeWeight

variable {D E X ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]

set_option maxHeartbeats 18300000 in
theorem normalizedTransverse_finiteTimeGrades_le_weight {ν : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    (label : X → D) (hLabel : Continuous label) (hIn : ∀ x, label x ∈ O) (d : ι → D)
    (B : D → Trace T (E →L[ℝ] E)) (g W : D → Trace T E)
    (hRate : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le (W x))
      (B x t (W x t)+g x t) (Icc 0 T) (t:ℝ))
    (N : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) {a R C F H : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hC : 0 ≤ C) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ O
    let b (z : ℝ × D) := traceExtension hT.le (B z.2) z.1
    let f (z : ℝ × D) := traceExtension hT.le (g z.2) z.1
    let w (z : ℝ × D) := traceExtension hT.le (W z.2) z.1
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ w S →
    let bJ (j : ℕ) (x : D) := iteratedDerivWithin j (fun r => b (r,x)) I t
    let fJ (j : ℕ) (x : D) := iteratedDerivWithin j (fun r => f (r,x)) I t
    let wJ (j : ℕ) (x : D) := iteratedDerivWithin j (fun r => w (r,x)) I t
    let J (u : D → E) (m : ℕ) (x : X) := q • orderedWordJet d u (label x) m
    (∀ j < N, ∀ m x, ‖orderedWordJet d (bJ j) (label x) m‖ ≤ C*weight m a R) →
    (∀ j < N, ∀ m, MemLp (J (fJ j) m) p ν ∧ lpNorm (J (fJ j) m) p ν ≤ F*weight m a R) →
    (∀ m, MemLp (J (wJ 0) m) p ν ∧ lpNorm (J (wJ 0) m) p ν ≤ H*weight m a R) →
    let M := 1+3*C*(2:ℝ)^N
    ∀ j ≤ N, ∀ m, MemLp (J (wJ j) m) p ν ∧ lpNorm (J (wJ j) m) p ν ≤
      ((F+H)*M^j)*weight m a R := by
  intro I S b f w hb hf hw bJ fJ wJ J hCoeff hForce hBase M
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  let U (j : ℕ) := (F+H)*M^j
  have hU (j : ℕ) : 0 ≤ U j := by dsimp only [U]; positivity
  have hUMono {i j : ℕ} (hij : i ≤ j) : U i ≤ U j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hij) (add_nonneg hF hH)
  change ∀ j ≤ N, ∀ m, MemLp (J (wJ j) m) p ν ∧ lpNorm (J (wJ j) m) p ν ≤ U j*weight m a R
  have hRun (j : ℕ) : j ≤ N → ∀ m, MemLp (J (wJ j) m) p ν ∧
      lpNorm (J (wJ j) m) p ν ≤ U j*weight m a R := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        intro _ m
        refine ⟨(hBase m).1,(hBase m).2.trans (mul_le_mul_of_nonneg_right ?_ (by unfold weight; positivity))⟩
        simpa only [U,pow_zero,mul_one] using (show H ≤ F+H from le_add_of_nonneg_left hF)
      | succ n =>
        intro hn m
        have hPrev (j : ℕ) (hj : j ≤ n) := ih j (Nat.lt_succ_of_le hj) (hj.trans ((Nat.le_succ n).trans hn))
        obtain ⟨hMem,hBound⟩ := normalizedTransverse_timeStepWeight_of_trace hp hT hO label hLabel hIn d
          B g W hRate n t q (fun _ => C) U ha hR (fun _ _ => hC) (fun j _ => hU j) hb hf hw
          (fun j hj => hCoeff j (hj.trans_lt (Nat.lt_of_succ_le hn))) hPrev (hForce n (Nat.lt_of_succ_le hn)) m
        refine ⟨hMem,hBound.trans (mul_le_mul_of_nonneg_right ?_ (by unfold weight; positivity))⟩
        have hPc : 0 ≤ 3*C*U n := by positivity
        have hnN : n ≤ N := (Nat.le_succ n).trans hn
        have hChoose : (∑ j ∈ range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
          exact_mod_cast Nat.sum_range_choose n
        have hSum : (∑ j ∈ range (n+1), (n.choose j:ℝ)*(3*C*U (n-j))) ≤ (2:ℝ)^N*(3*C*U n) := calc
          _ ≤ ∑ j ∈ range (n+1), (n.choose j:ℝ)*(3*C*U n) := by
            apply sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hUMono (Nat.sub_le n j)) (by positivity)) (Nat.cast_nonneg _)
          _ = (2:ℝ)^n*(3*C*U n) := by rw [← sum_mul,hChoose]
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnN) hPc
        have hFU : F ≤ U n := (le_add_of_nonneg_right hH).trans (by simpa [U] using hUMono (Nat.zero_le n))
        calc
          _ ≤ U n+(2:ℝ)^N*(3*C*U n) := add_le_add hFU hSum
          _ = U (n+1) := by simp only [U,pow_succ,M]; ring
  exact hRun

end ChaplyginBlowup.Ray
