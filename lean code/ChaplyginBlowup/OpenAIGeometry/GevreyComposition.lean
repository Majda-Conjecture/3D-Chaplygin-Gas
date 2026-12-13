import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/- Source: OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
   Euler/GevreyCompositionPartitions.lean and Euler/GevreyComposition.lean.
   Apache License 2.0. The imports and module boundary have been combined,
   and the finite differentiability-order comparison is supplied explicitly. -/

/-!
# A factorial-square bound for the partitions in Faà di Bruno's formula

The estimate is uniform in the order.  Extending a partition either creates a
singleton or increases one old part, so the factorial-square weight grows by
at most `(n + 1)^2 * (x + 2)`.  This avoids replacing every derivative in the
composition formula by the largest derivative bound.
-/

noncomputable section

open scoped BigOperators

namespace EulerGevreyComposition

variable {n : ℕ}

lemma sum_partSize (c : OrderedFinpartition n) :
    ∑ i, c.partSize i = n := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr c.equivSigma

lemma sum_partSize_real (c : OrderedFinpartition n) :
    ∑ i, (c.partSize i : ℝ) = n := by
  exact_mod_cast sum_partSize c

lemma sum_partSize_succ_sq_le (c : OrderedFinpartition n) :
    ∑ i, ((c.partSize i : ℝ) + 1)^2 ≤ 2 * ((n : ℝ) + 1)^2 := by
  have hl : (c.length : ℝ) ≤ n := by exact_mod_cast c.length_le
  calc
    _ ≤ ∑ i, ((n : ℝ) + 1) * ((c.partSize i : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (c.partSize i : ℝ) ≤ n := by exact_mod_cast c.partSize_le i
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ (c.partSize i : ℝ) + 1 by positivity)]
    _ = ((n : ℝ) + 1) * ((n : ℝ) + c.length) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_partSize_real]
      simp
    _ ≤ _ := by nlinarith

def factorialProduct (c : OrderedFinpartition n) : ℝ :=
  ∏ i, ((c.partSize i).factorial : ℝ)

def partitionWeight (x : ℝ) (c : OrderedFinpartition n) : ℝ :=
  x^c.length * ((c.length.factorial : ℝ) * factorialProduct c)^2

def partitionSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ c : OrderedFinpartition n, partitionWeight x c

lemma partitionWeight_nonneg (x : ℝ) (hx : 0 ≤ x) (c : OrderedFinpartition n) :
    0 ≤ partitionWeight x c := by
  unfold partitionWeight
  positivity

lemma factorialProduct_extendLeft (c : OrderedFinpartition n) :
    factorialProduct c.extendLeft = factorialProduct c := by
  change (∏ i : Fin (c.length+1),
    (Nat.factorial (Fin.cons (α := fun _ => ℕ) 1 c.partSize i) : ℝ)) =
    ∏ i : Fin c.length, ((c.partSize i).factorial : ℝ)
  rw [Fin.prod_univ_succ]
  simp

lemma factorialProduct_extendMiddle (c : OrderedFinpartition n) (i : Fin c.length) :
    factorialProduct (c.extendMiddle i) =
      ((c.partSize i : ℝ) + 1) * factorialProduct c := by
  change (∏ j : Fin c.length,
    ((Function.update c.partSize i (c.partSize i+1) j).factorial : ℝ)) =
      ((c.partSize i : ℝ) + 1) * ∏ j : Fin c.length, ((c.partSize j).factorial : ℝ)
  have he : (fun j : Fin c.length =>
      ((Function.update c.partSize i (c.partSize i+1) j).factorial : ℝ)) =
      fun j => (if j = i then (c.partSize i : ℝ) + 1 else 1) *
        ((c.partSize j).factorial : ℝ) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [Nat.factorial_succ]
    · simp [h]
  rw [he, Finset.prod_mul_distrib]
  simp

lemma partitionWeight_extendLeft (x : ℝ) (c : OrderedFinpartition n) :
    partitionWeight x c.extendLeft =
      (x * ((c.length : ℝ) + 1)^2) * partitionWeight x c := by
  simp only [partitionWeight, OrderedFinpartition.extendLeft_length,
    factorialProduct_extendLeft, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  ring

lemma partitionWeight_extendMiddle (x : ℝ) (c : OrderedFinpartition n) (i : Fin c.length) :
    partitionWeight x (c.extendMiddle i) =
      ((c.partSize i : ℝ) + 1)^2 * partitionWeight x c := by
  simp only [partitionWeight, OrderedFinpartition.extendMiddle_length,
    factorialProduct_extendMiddle]
  ring

lemma partitionSum_succ (n : ℕ) (x : ℝ) :
    partitionSum (n+1) x =
      ∑ c : OrderedFinpartition n,
        (x * ((c.length : ℝ) + 1)^2 + ∑ i, ((c.partSize i : ℝ) + 1)^2) *
          partitionWeight x c := by
  unfold partitionSum
  rw [← (OrderedFinpartition.extendEquiv n).sum_comp]
  simp only [Fintype.sum_sigma, Fintype.sum_option, OrderedFinpartition.extendEquiv_apply,
    OrderedFinpartition.extend_none, OrderedFinpartition.extend_some,
    partitionWeight_extendLeft, partitionWeight_extendMiddle, ← Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma partitionSum_succ_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    partitionSum (n+1) x ≤ ((n : ℝ) + 1)^2 * (x+2) * partitionSum n x := by
  rw [partitionSum_succ, partitionSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  have hl : (c.length : ℝ) ≤ n := by exact_mod_cast c.length_le
  have hs : ((c.length : ℝ) + 1)^2 ≤ ((n : ℝ) + 1)^2 := by gcongr
  apply mul_le_mul_of_nonneg_right _ (partitionWeight_nonneg x hx c)
  calc
    _ ≤ x * ((n : ℝ) + 1)^2 + 2 * ((n : ℝ) + 1)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hs hx) (sum_partSize_succ_sq_le c)
    _ = _ := by ring

/-- The entire factorial-square Faà di Bruno partition sum has one fixed
exponential radius, independent of the differentiation order. -/
theorem partitionSum_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    partitionSum n x ≤ (x+2)^n * (n.factorial : ℝ)^2 := by
  induction n with
  | zero =>
    simp [partitionSum, partitionWeight, factorialProduct,
      OrderedFinpartition.default_eq]
  | succ n ih =>
    calc
      _ ≤ ((n : ℝ) + 1)^2 * (x+2) * partitionSum n x :=
        partitionSum_succ_le n x hx
      _ ≤ ((n : ℝ) + 1)^2 * (x+2) * ((x+2)^n * (n.factorial : ℝ)^2) := by
        gcongr
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring

end EulerGevreyComposition

/-!
# Composition preserves the Gevrey-two factorial bound

The inner function is only bounded in positive derivative orders, allowing
unbounded coordinate changes such as a flow on all of Euclidean space.
The Faà di Bruno partition estimate gives the fixed output radius
`R * (B*S + 2)`, independently of the derivative order.
-/

noncomputable section

open scoped BigOperators ContDiff

namespace EulerGevreyComposition

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma partition_bound_factorization {n : ℕ} (c : OrderedFinpartition n)
    (A B R S : ℝ) :
    (A * S^c.length * (c.length.factorial : ℝ)^2) *
        (∏ i, B * R^(c.partSize i) * ((c.partSize i).factorial : ℝ)^2) =
      A * R^n * partitionWeight (B*S) c := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_partSize, Finset.prod_pow]
  unfold partitionWeight factorialProduct
  rw [mul_pow]
  ring

/-- A factorial-square bound for a formal Taylor composition, using exactly the
derivatives that occur in its order-`n` Faà di Bruno formula. -/
theorem norm_taylorComp_le
    (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F)
    (n : ℕ) (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hq : ∀ j ≤ n, ‖q j‖ ≤ A * S^j * (j.factorial : ℝ)^2)
    (hp : ∀ j, 0 < j → j ≤ n → ‖p j‖ ≤ B * R^j * (j.factorial : ℝ)^2) :
    ‖q.taylorComp p n‖ ≤ A * (R*(B*S+2))^n * (n.factorial : ℝ)^2 := by
  have hterm (c : OrderedFinpartition n) :
      ‖q.compAlongOrderedFinpartition p c‖ ≤ A * R^n * partitionWeight (B*S) c := by
    calc
      _ ≤ ‖q c.length‖ * ∏ i, ‖p (c.partSize i)‖ :=
        c.norm_compAlongOrderedFinpartition_le _ _
      _ ≤ (A * S^c.length * (c.length.factorial : ℝ)^2) *
          (∏ i, B * R^(c.partSize i) * ((c.partSize i).factorial : ℝ)^2) := by
        apply mul_le_mul (hq _ c.length_le)
        · apply Finset.prod_le_prod
          · intro i _
            exact norm_nonneg _
          · intro i _
            exact hp _ (c.partSize_pos i) (c.partSize_le i)
        · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
        · positivity
      _ = _ := partition_bound_factorization c A B R S
  calc
    _ ≤ ∑ c : OrderedFinpartition n, ‖q.compAlongOrderedFinpartition p c‖ :=
      norm_sum_le _ _
    _ ≤ ∑ c : OrderedFinpartition n, A * R^n * partitionWeight (B*S) c :=
      Finset.sum_le_sum (fun c _ => hterm c)
    _ = A * R^n * partitionSum n (B*S) := by
      rw [partitionSum, Finset.mul_sum]
    _ ≤ A * R^n * ((B*S+2)^n * (n.factorial : ℝ)^2) := by
      exact mul_le_mul_of_nonneg_left (partitionSum_le n (B*S) (mul_nonneg hB hS))
        (mul_nonneg hA (pow_nonneg hR n))
    _ = _ := by rw [mul_pow]; ring

/-- The actual derivative of a composition obeys a Gevrey-two bound with a
single fixed radius.  Only finite jets at the two relevant points are needed. -/
theorem norm_iteratedFDeriv_comp_gevrey_at
    (f : E → F) (g : F → G) (n : ℕ) (x : E)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hgjet : ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A * S^j * (j.factorial : ℝ)^2)
    (hfjet : ∀ j, 0 < j → j ≤ n →
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * R^j * (j.factorial : ℝ)^2) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      A * (R*(B*S+2))^n * (n.factorial : ℝ)^2 := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  exact norm_taylorComp_le (ftaylorSeries ℝ g (f x)) (ftaylorSeries ℝ f x)
    n A B R S hA hB hR hS hgjet hfjet

/-- Uniform all-order composition bound.  In particular the output radius
does not grow with `n` and the outer amplitude remains linear. -/
theorem norm_iteratedFDeriv_comp_gevrey
    (f : E → F) (g : F → G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hgjet : ∀ j y, ‖iteratedFDeriv ℝ j g y‖ ≤ A * S^j * (j.factorial : ℝ)^2)
    (hfjet : ∀ j, 0 < j → ∀ x,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * R^j * (j.factorial : ℝ)^2)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      A * (R*(B*S+2))^n * (n.factorial : ℝ)^2 := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  apply norm_iteratedFDeriv_comp_gevrey_at f g n x
    (hf.contDiffAt.of_le hn) (hg.contDiffAt.of_le hn)
    A B R S hA hB hR hS
  · exact fun j _ => hgjet j (f x)
  · exact fun j hj _ => hfjet j hj x

end EulerGevreyComposition
