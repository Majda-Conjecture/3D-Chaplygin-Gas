import ChaplyginBlowup.NewtonCorrectionLimit
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.ENNReal.Real

/-! Construct the Newton iterates using the right inverse at the current
iterate and radius. The ball condition is available before each solve. -/

noncomputable section
open Filter
open scoped BigOperators ENNReal Topology
namespace ChaplyginBlowup.Newton

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 4000000 in
/-- A quadratic residual with the manuscript's two radius losses admits
actual Newton iterates in the same ball, with the closed linear constraint.
`E₀ n` and `E₁ n` are the correction gauges before and after the first loss.
The residual gauge `F₀ (n+1)` includes both losses. Each inverse is
used on an iterate satisfying the same closed linear constraint. -/
theorem exists_correction_of_quadratic_rightInverse_on_radii_in_constraint
    {A B ball : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSmall : Real.exp (-A) ≤ 1/2) (hBall : 2*Real.exp (-A) ≤ ball)
    (Φ : E → F) (D : E → E →L[ℝ] F) (Q : E → F) (L : E →L[ℝ] G)
    (hDer : ∀ z, HasFDerivAt Φ (D z) z)
    (hTaylor : ∀ z h, Φ (z+h) = Φ z+D z h+Q h)
    (E₀ E₁ : ℕ → E → ℝ≥0∞) (F₀ : ℕ → F → ℝ≥0∞) (loss : ℕ → ℝ)
    (hEzero : E₀ 0 0 = 0)
    (hENorm : ∀ n h, ENNReal.ofReal ‖h‖ ≤ E₁ n h) (hFNorm : ∀ n f, ENNReal.ofReal ‖f‖ ≤ F₀ n f)
    (hAdd : ∀ n z h, E₀ (n+1) (z+h) ≤ E₀ n z+E₁ n h)
    (hLoss : ∀ n, 3*loss n ≤ (2-Real.sqrt 2)*B*Real.sqrt 2^n)
    (hInit : F₀ 0 (Φ 0) ≤ ENNReal.ofReal (Real.exp (-A-B)))
    (hInverse : ∀ n z, E₀ n z ≤ ENNReal.ofReal ball → L z = 0 →
      F₀ n (Φ z) ≠ ⊤ → ∃ h : E,
      D z h = -Φ z ∧ L h = 0 ∧ E₁ n h ≤ ENNReal.ofReal (Real.exp (loss n))*F₀ n (Φ z))
    (hQ : ∀ n h, F₀ (n+1) (Q h) ≤ ENNReal.ofReal (Real.exp (loss n))*(E₁ n h)^2) :
    ∃ h : ℕ → E,
      let z (n : ℕ) := ∑ i ∈ Finset.range n, h i
      let zLimit := ∑' n, h n
      (∀ n, E₀ n (z n) ≤ ENNReal.ofReal ball ∧ D (z n) (h n) = -Φ (z n) ∧ L (h n) = 0 ∧
        F₀ n (Φ (z n)) ≤ ENNReal.ofReal (Real.exp (-((2:ℝ)^n*A)-Real.sqrt 2^n*B)) ∧
        E₁ n (h n) ≤ ENNReal.ofReal (Real.exp (-((2:ℝ)^n*A)))) ∧
      HasSum h zLimit ∧ Tendsto z atTop (𝓝 zLimit) ∧ Φ zLimit = 0 ∧ L zLimit = 0 ∧
      ‖zLimit‖ ≤ 2*Real.exp (-A) := by
  classical
  let inc (n : ℕ) := Real.exp (-((2:ℝ)^n*A))
  let R (n : ℕ) := Real.exp (-((2:ℝ)^n*A)-Real.sqrt 2^n*B)
  let limit (n : ℕ) := ∑ i ∈ Finset.range n, inc i
  obtain ⟨hInc,hTot⟩ := correction_budget hA hSmall
  have hBallN (n : ℕ) : limit n ≤ ball :=
    ((hInc.sum_le_tsum (Finset.range n) (fun _ _ => Real.exp_nonneg _)).trans hTot).trans hBall
  have hSq (n : ℕ) : 0 ≤ Real.sqrt 2^n*B := mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) n) hB
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hCost (n : ℕ) : loss n ≤ Real.sqrt 2^n*B := by
    have he : (2-Real.sqrt 2)*B*Real.sqrt 2^n = (2-Real.sqrt 2)*(Real.sqrt 2^n*B) := by ring
    have hi : (2-Real.sqrt 2)*(Real.sqrt 2^n*B) ≤ 2*(Real.sqrt 2^n*B) := by
      exact mul_le_mul_of_nonneg_right (sub_le_self _ hsqrt) (hSq n)
    have hj := (hLoss n).trans (he.le.trans hi)
    linarith only [hj,hSq n]
  let S (n : ℕ) := {z : E // E₀ n z ≤ ENNReal.ofReal (limit n) ∧ F₀ n (Φ z) ≤ ENNReal.ofReal (R n) ∧ L z = 0}
  let start : S 0 := by
    refine ⟨0,?_,?_,map_zero L⟩
    · simp [limit,hEzero]
    · simpa only [R,pow_zero,one_mul] using hInit
  have hExists (n : ℕ) (z : S n) :=
    hInverse n z.1 (z.property.1.trans (ENNReal.ofReal_le_ofReal (hBallN n))) z.property.2.2
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top z.property.2.1)
  let correction (n : ℕ) (z : S n) : E := Classical.choose (hExists n z)
  have hCorrection (n : ℕ) (z : S n) := Classical.choose_spec (hExists n z)
  have hExpMul (x y : ℝ) : ENNReal.ofReal (Real.exp x)*ENNReal.ofReal (Real.exp y) =
      ENNReal.ofReal (Real.exp (x+y)) := by
    rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hExpSq (x : ℝ) : (ENNReal.ofReal (Real.exp x))^2 =
      ENNReal.ofReal (Real.exp (2*x)) := by
    rw [pow_two,hExpMul,two_mul]
  have hCorrectionBound (n : ℕ) (z : S n) :
      E₁ n (correction n z) ≤ ENNReal.ofReal (inc n) := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (loss n))*F₀ n (Φ z.1) := (hCorrection n z).2.2
      _ ≤ ENNReal.ofReal (Real.exp (loss n))*ENNReal.ofReal (R n) :=
        mul_le_mul' le_rfl z.property.2.1
      _ ≤ _ := by
        dsimp only [R,inc]
        rw [hExpMul]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        linarith only [hCost n]
  have hNextResidual (n : ℕ) (z : S n) :
      F₀ (n+1) (Φ (z.1+correction n z)) ≤ ENNReal.ofReal (R (n+1)) := by
    let h := correction n z
    let q := ENNReal.ofReal (Real.exp (loss n))
    let f := F₀ n (Φ z.1)
    have hh : Φ (z.1+h) = Q h := by
      rw [hTaylor,(hCorrection n z).1,add_neg_cancel,zero_add]
    calc
      _ = F₀ (n+1) (Q h) := congrArg (F₀ (n+1)) hh
      _ ≤ q*(E₁ n h)^2 := hQ n h
      _ ≤ q*(q*f)^2 := mul_le_mul' le_rfl (pow_le_pow_left' (hCorrection n z).2.2 _)
      _ = ENNReal.ofReal (Real.exp (3*loss n))*f^2 := by
        rw [mul_pow,← mul_assoc]
        dsimp only [q]
        rw [hExpSq,hExpMul,show loss n+2*loss n=3*loss n by ring]
      _ ≤ ENNReal.ofReal (Real.exp ((2-Real.sqrt 2)*B*Real.sqrt 2^n))*f^2 :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hLoss n))) le_rfl
      _ ≤ ENNReal.ofReal (Real.exp ((2-Real.sqrt 2)*B*Real.sqrt 2^n))*
          (ENNReal.ofReal (R n))^2 := mul_le_mul' le_rfl (pow_le_pow_left' z.property.2.1 _)
      _ = ENNReal.ofReal (R (n+1)) := by
        dsimp only [R]
        rw [hExpSq,hExpMul,pow_succ,pow_succ]
        congr 2
        ring
  let next (n : ℕ) (z : S n) : S (n+1) := ⟨z.1+correction n z,by
    refine ⟨(hAdd n z.1 (correction n z)).trans ((add_le_add z.property.1 (hCorrectionBound n z)).trans ?_),
      hNextResidual n z,?_⟩
    · rw [show limit (n+1) = limit n+inc n from Finset.sum_range_succ inc n,
        ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => Real.exp_nonneg _)) (Real.exp_nonneg _)]
    · rw [map_add,z.property.2.2,(hCorrection n z).2.1,add_zero]⟩
  let iter : (n : ℕ) → S n := Nat.rec start next
  let h (n : ℕ) := correction n (iter n)
  have hSum (n : ℕ) : (iter n).1 = ∑ i ∈ Finset.range n,h i := by
    induction n with
    | zero => simp [iter,start]
    | succ n ih =>
      change (iter n).1+h n = _
      rw [Finset.sum_range_succ,ih]
  have hInitConstraint (n : ℕ) : L (h n) = 0 := (hCorrection n (iter n)).2.1
  have hNormCorr (n : ℕ) : ‖h n‖ ≤ inc n :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
      ((hENorm n (h n)).trans (hCorrectionBound n (iter n)))
  have hDecay (n : ℕ) : ‖Φ (∑ i ∈ Finset.range n,h i)‖ ≤ inc n := by
    rw [← hSum n]
    apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
    refine ((hFNorm n (Φ ((iter n).1))).trans (iter n).property.2.1).trans ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_self _ (hSq n)))
  have hΦ : Continuous Φ := continuous_iff_continuousAt.mpr fun z => (hDer z).continuousAt
  refine ⟨h,?_,correction_limit_of_residual_decay hA hSmall Φ hΦ L h hInitConstraint hNormCorr hDecay⟩
  intro n
  dsimp only
  rw [← hSum n]
  exact ⟨(iter n).property.1.trans (ENNReal.ofReal_le_ofReal (hBallN n)),(hCorrection n (iter n)).1,hInitConstraint n,
    (iter n).property.2.1,hCorrectionBound n (iter n)⟩

/-- The original inverse assumption remains sufficient when it is
available on the whole ball. -/
theorem exists_correction_of_quadratic_rightInverse_on_radii
    {A B ball : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSmall : Real.exp (-A) ≤ 1/2) (hBall : 2*Real.exp (-A) ≤ ball)
    (Φ : E → F) (D : E → E →L[ℝ] F) (Q : E → F) (L : E →L[ℝ] G)
    (hDer : ∀ z, HasFDerivAt Φ (D z) z)
    (hTaylor : ∀ z h, Φ (z+h) = Φ z+D z h+Q h)
    (E₀ E₁ : ℕ → E → ℝ≥0∞) (F₀ : ℕ → F → ℝ≥0∞) (loss : ℕ → ℝ)
    (hEzero : E₀ 0 0 = 0)
    (hENorm : ∀ n h, ENNReal.ofReal ‖h‖ ≤ E₁ n h) (hFNorm : ∀ n f, ENNReal.ofReal ‖f‖ ≤ F₀ n f)
    (hAdd : ∀ n z h, E₀ (n+1) (z+h) ≤ E₀ n z+E₁ n h)
    (hLoss : ∀ n, 3*loss n ≤ (2-Real.sqrt 2)*B*Real.sqrt 2^n)
    (hInit : F₀ 0 (Φ 0) ≤ ENNReal.ofReal (Real.exp (-A-B)))
    (hInverse : ∀ n z, E₀ n z ≤ ENNReal.ofReal ball → F₀ n (Φ z) ≠ ⊤ → ∃ h : E,
      D z h = -Φ z ∧ L h = 0 ∧ E₁ n h ≤ ENNReal.ofReal (Real.exp (loss n))*F₀ n (Φ z))
    (hQ : ∀ n h, F₀ (n+1) (Q h) ≤ ENNReal.ofReal (Real.exp (loss n))*(E₁ n h)^2) :
    ∃ h : ℕ → E,
      let z (n : ℕ) := ∑ i ∈ Finset.range n, h i
      let zLimit := ∑' n, h n
      (∀ n, E₀ n (z n) ≤ ENNReal.ofReal ball ∧ D (z n) (h n) = -Φ (z n) ∧ L (h n) = 0 ∧
        F₀ n (Φ (z n)) ≤ ENNReal.ofReal (Real.exp (-((2:ℝ)^n*A)-Real.sqrt 2^n*B)) ∧
        E₁ n (h n) ≤ ENNReal.ofReal (Real.exp (-((2:ℝ)^n*A)))) ∧
      HasSum h zLimit ∧ Tendsto z atTop (𝓝 zLimit) ∧ Φ zLimit = 0 ∧ L zLimit = 0 ∧
      ‖zLimit‖ ≤ 2*Real.exp (-A) :=
  exists_correction_of_quadratic_rightInverse_on_radii_in_constraint hA hB hSmall hBall
    Φ D Q L hDer hTaylor E₀ E₁ F₀ loss hEzero hENorm hFNorm hAdd hLoss hInit
    (fun n z hBall _ hFin => hInverse n z hBall hFin) hQ

end ChaplyginBlowup.Newton
