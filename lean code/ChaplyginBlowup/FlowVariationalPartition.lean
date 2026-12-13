import ChaplyginBlowup.OrderedFinpartitionCount
import Mathlib.Order.Preorder.Finite

/-! Separate the one-block term in the composition formula from the
remaining terms. The partition representation and size sum are the
ones used in OpenAI's GevreyComposition.lean. -/

noncomputable section

open Set Finset OrderedFinpartition ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

private def singleFlowBlock (n : ℕ) (hn : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := by intro i _ j _ h; exact (h (Subsingleton.elim i j)).elim
  cover j := ⟨0,j,rfl⟩

private theorem eq_singleFlowBlock_of_length_one {n : ℕ} (hn : 0 < n)
    (c : OrderedFinpartition n) (hl : c.length = 1) : c = singleFlowBlock n hn := by
  have hSum := EulerGevreyComposition.sum_partSize c
  rcases c with ⟨k,partSize,hPos,emb,hMono,hOrd,hD,hCov⟩
  change k = 1 at hl
  subst k
  have hSize : partSize = fun _ => n := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    change ∑ i : Fin 1, partSize i = n at hSum
    simpa only [Fin.sum_univ_one] using hSum
  subst partSize
  have hEmb : emb = fun _ => id := funext fun i => (hMono i).eq_id
  subst emb
  rfl

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 5500000 in
/-- The exact principal term of the Fréchet chain rule is the homogeneous
coefficient of the differentiated flow equation. -/
theorem iteratedFDeriv_comp_eq_linear_add_rest {n : ℕ} (hn : 0 < n)
    {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) :
    iteratedFDeriv ℝ n (g ∘ f) x =
      (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) +
      ∑ c : OrderedFinpartition n with 2 ≤ c.length,
        c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
          (fun i => iteratedFDeriv ℝ (c.partSize i) f x) := by
  classical
  let d := singleFlowBlock n hn
  let P (c : OrderedFinpartition n) := c.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.length g (f x)) (fun i => iteratedFDeriv ℝ (c.partSize i) f x)
  have hTerm : P d =
      (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) := by
    ext v
    change iteratedFDeriv ℝ 1 g (f x) (fun _ => iteratedFDeriv ℝ n f x (v ∘ id)) =
      fderiv ℝ g (f x) (iteratedFDeriv ℝ n f x v)
    rw [iteratedFDeriv_one_apply,Function.comp_id]
  have hSet : (Finset.univ.erase d : Finset (OrderedFinpartition n)) =
      Finset.univ.filter fun c => 2 ≤ c.length := by
    ext c
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_filter,true_and]
    constructor
    · intro h
      have hp := c.length_pos hn
      by_contra! ht
      exact h (eq_singleFlowBlock_of_length_one hn c (by omega))
    · intro h e
      subst c
      change 2 ≤ 1 at h
      omega
  rw [iteratedFDeriv_comp hg hf le_rfl]
  change (∑ c : OrderedFinpartition n, P c) = _ + ∑ c : OrderedFinpartition n with 2 ≤ c.length, P c
  rw [← hTerm,← hSet,add_comm]
  exact (Finset.sum_erase_add (s := (Finset.univ : Finset (OrderedFinpartition n)))
    P (Finset.mem_univ d)).symm

/-- The derivative orders selected in the manuscript on the advecting
field and on the flow factors sum exactly to the interpolation order. -/
theorem flowPartition_derivative_count {n r : ℕ} (hn : 0 < n) (hr : n ≤ r)
    (c : OrderedFinpartition n) :
    (c.length-1+(r-n))+(∑ i : Fin c.length, (c.partSize i-1)) = r-1 := by
  have hN : c.length ≤ n := c.length_le
  have hP : 0 < c.length := c.length_pos hn
  have hSum : (∑ i : Fin c.length, (c.partSize i-1)) + c.length = n := by
    calc
      _ = ∑ i : Fin c.length, (c.partSize i-1+1) := by simp [sum_add_distrib]
      _ = ∑ i : Fin c.length, c.partSize i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (c.partSize_pos i)
      _ = _ := EulerGevreyComposition.sum_partSize c
  omega

theorem flowPartition_size_lt {n : ℕ} (c : OrderedFinpartition n)
    (hc : 2 ≤ c.length) (i : Fin c.length) : c.partSize i < n := by
  classical
  letI : Nontrivial (Fin c.length) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨j,hji⟩ := exists_ne i
  have hRest : 0 < ∑ k ∈ (univ : Finset (Fin c.length)).erase i, c.partSize k :=
    (c.partSize_pos j).trans_le (single_le_sum (fun k _ => Nat.zero_le (c.partSize k))
      (mem_erase.mpr ⟨hji,mem_univ j⟩))
  have hSum := sum_erase_add (s := (univ : Finset (Fin c.length))) c.partSize (mem_univ i)
  rw [EulerGevreyComposition.sum_partSize c] at hSum
  omega

/-- The outer and inner interpolation fractions for an actual partition
have sum one, with a positive fraction on the velocity field. -/
theorem flowPartition_interpolation_fractions {n r : ℕ} (hn : 0 < n) (hr : n ≤ r)
    (hr₂ : 2 ≤ r) (c : OrderedFinpartition n) (hc : 2 ≤ c.length) :
    let m : ℝ := ((r-1 : ℕ) : ℝ)
    let θ : ℝ := ((c.length-1+(r-n) : ℕ) : ℝ)/m
    0 < θ ∧ θ ≤ 1 ∧ (c.length:ℝ)-1 ≤ m*θ ∧
      ∑ i : Fin c.length, ((c.partSize i-1:ℕ):ℝ)/m = 1-θ := by
  intro m θ
  let a : ℕ := c.length-1+(r-n)
  let b : ℕ := ∑ i : Fin c.length, (c.partSize i-1)
  have hCount : a+b = r-1 := flowPartition_derivative_count hn hr c
  have ha : 0 < a := by dsimp only [a]; omega
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast (show 0 < r-1 by omega)
  have hAr : (a:ℝ) ≤ m := by
    dsimp only [m]
    exact_mod_cast (show a ≤ r-1 by omega)
  have hAl : (c.length:ℝ)-1 ≤ (a:ℝ) := by
    rw [← Nat.cast_one,← Nat.cast_sub (by omega : 1 ≤ c.length)]
    exact_mod_cast (show c.length-1 ≤ a from Nat.le_add_right ..)
  have ht : θ = (a:ℝ)/m := rfl
  refine ⟨div_pos (by exact_mod_cast ha) hm,(div_le_one₀ hm).2 hAr,?_,?_⟩
  · calc
      _ ≤ (a:ℝ) := hAl
      _ = m*θ := by rw [ht]; field_simp
  · have hR : (a:ℝ)+(b:ℝ) = m := by
      dsimp only [m]
      exact_mod_cast hCount
    have hf := congrArg (fun y : ℝ => y/m) hR
    rw [add_div,div_self hm.ne'] at hf
    rw [← Finset.sum_div,← Nat.cast_sum]
    change (b:ℝ)/m = 1-θ
    rw [ht]
    linarith only [hf]

/-- Collect the powers of the low and high flow norms in the ordered
partition. The high flow norm occurs with exactly the complementary
fraction of the high velocity norm. -/
theorem flowPartition_product_of_norm_powers {n r : ℕ} (hn : 0 < n) (hr : n ≤ r)
    (hr₂ : 2 ≤ r) (c : OrderedFinpartition n) (hc : 2 ≤ c.length)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    let m : ℝ := ((r-1:ℕ):ℝ)
    let θ : ℝ := ((c.length-1+(r-n):ℕ):ℝ)/m
    let α (i : Fin c.length) := ((c.partSize i-1:ℕ):ℝ)/m
    (∏ i : Fin c.length, U^(1-α i)*V^(α i)) = U^((c.length:ℝ)-1+θ)*V^(1-θ) := by
  intro m θ α
  have hSum : (∑ i : Fin c.length, α i) = 1-θ :=
    (flowPartition_interpolation_fractions hn hr hr₂ c hc).2.2.2
  have hLow : (∑ i : Fin c.length, (1-α i)) = (c.length:ℝ)-1+θ := by
    rw [Finset.sum_sub_distrib,hSum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    ring
  rw [Finset.prod_mul_distrib,← Real.rpow_sum_of_pos hU,← Real.rpow_sum_of_pos hV,hLow,hSum]

end ChaplyginBlowup
