import ChaplyginBlowup.GevreyFiniteCommutator
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Algebra

/-! The finite Gevrey energies pass to a strong limit of all the
coordinate derivatives. The continuous-map evaluation and monotone
cutoff argument is the one used in Euler/GevreyEnergyPathLimit.lean
at revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd. Here the
coordinates are the ordinary Cartesian words on the physical space
and there is no time-dependent incompressible metric. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

variable {E : Type*} [NormedAddCommGroup E]

/-- Sum over the degree-`n` spatial words of the fixed Sobolev norm
of order `b` of the corresponding differentiated field. -/
def gevreyCoordinateNorm (b n : ℕ) (Y : List (Fin 3) → E) : ℝ :=
  ∑ I : Fin n → Fin 3, Real.sqrt (∑ j ∈ Finset.range (b+1), ∑ J : Fin j → Fin 3,
    ‖Y (List.ofFn J ++ List.ofFn I)‖^2)

def gevreyPartialNorm (b n : ℕ) (r : ℝ) (Y : List (Fin 3) → E) : ℝ :=
  ∑ j ∈ Finset.range (n+1), seedGevreyWeight r j*gevreyCoordinateNorm b j Y

theorem gevreyCoordinateNorm_smul [NormedSpace ℝ E] (b n : ℕ) (a : ℝ)
    (Y : List (Fin 3) → E) :
    gevreyCoordinateNorm b n (fun l => a • Y l) = ‖a‖*gevreyCoordinateNorm b n Y := by
  unfold gevreyCoordinateNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  simp only [norm_smul,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg ‖a‖),
    Real.sqrt_sq (norm_nonneg a)]

theorem gevreyPartialNorm_smul [NormedSpace ℝ E] (b n : ℕ) (r a : ℝ)
    (Y : List (Fin 3) → E) :
    gevreyPartialNorm b n r (fun l => a • Y l) = ‖a‖*gevreyPartialNorm b n r Y := by
  unfold gevreyPartialNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [gevreyCoordinateNorm_smul]; ring)

theorem gevreyCoordinateNorm_nonneg (b n : ℕ) (Y : List (Fin 3) → E) :
    0 ≤ gevreyCoordinateNorm b n Y := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

theorem gevreyPartialNorm_mono (b : ℕ) {n m : ℕ} (hnm : n ≤ m) {r : ℝ}
    (hr : 0 ≤ r) (Y : List (Fin 3) → E) :
    gevreyPartialNorm b n r Y ≤ gevreyPartialNorm b m r Y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnm))
  intro j _ _
  exact mul_nonneg (div_nonneg (pow_nonneg hr _) (sq_nonneg _)) (gevreyCoordinateNorm_nonneg b j Y)

private theorem norm_coordinateWord_le_block (b n : ℕ) (Y : List (Fin 3) → E)
    (I : Fin n → Fin 3) :
    ‖Y (List.ofFn I)‖ ≤ Real.sqrt (∑ j ∈ Finset.range (b+1), ∑ J : Fin j → Fin 3,
      ‖Y (List.ofFn J++List.ofFn I)‖^2) := by
  let A (j : ℕ) := ∑ J : Fin j → Fin 3, ‖Y (List.ofFn J++List.ofFn I)‖^2
  have h₀ : A 0 = ‖Y (List.ofFn I)‖^2 := by simp [A]
  have hA (j : ℕ) : 0 ≤ A j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA₀ : A 0 ≤ ∑ j ∈ Finset.range (b+1), A j :=
    Finset.single_le_sum (fun j _ => hA j) (Finset.mem_range.mpr (Nat.zero_lt_succ b))
  have hB := Real.sqrt_le_sqrt hA₀
  rw [h₀,Real.sqrt_sq (norm_nonneg _)] at hB
  exact hB

/-- The literal derivative tensors can use the sum over the same words
that occurs in the Gevrey norm, with no extra order-dependent loss. -/
theorem sum_norm_coordinateWords_le_of_gevreyPartialNorm (b n : ℕ)
    {r M : ℝ} (hr : 0 < r) (Y : List (Fin 3) → E)
    (hM : gevreyPartialNorm b n r Y ≤ M) :
    (∑ I : Fin n → Fin 3, ‖Y (List.ofFn I)‖) ≤ M/seedGevreyWeight r n := by
  have hC : (∑ I : Fin n → Fin 3, ‖Y (List.ofFn I)‖) ≤ gevreyCoordinateNorm b n Y :=
    Finset.sum_le_sum fun I _ => norm_coordinateWord_le_block b n Y I
  have hW (j : ℕ) : 0 < seedGevreyWeight r j := by unfold seedGevreyWeight; positivity
  have hD : seedGevreyWeight r n*gevreyCoordinateNorm b n Y ≤ gevreyPartialNorm b n r Y :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hW j).le (gevreyCoordinateNorm_nonneg b j Y))
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  exact (le_div_iff₀ (hW n)).2 (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hC (hW n).le).trans (hD.trans hM))

/-- Each genuine coordinate derivative is bounded by the term of its own order. -/
theorem norm_coordinateJet_le_of_gevreyPartialNorm (b : ℕ) (l : List (Fin 3))
    {r M : ℝ} (hr : 0 < r) (Y : List (Fin 3) → E)
    (hM : gevreyPartialNorm b l.length r Y ≤ M) :
    ‖Y l‖ ≤ M/seedGevreyWeight r l.length := by
  let I : Fin l.length → Fin 3 := l.get
  have hI : List.ofFn I = l := List.ofFn_get l
  have h : ‖Y (List.ofFn I)‖ ≤ ∑ w : Fin l.length → Fin 3, ‖Y (List.ofFn w)‖ :=
    Finset.single_le_sum (f := fun w : Fin l.length → Fin 3 => ‖Y (List.ofFn w)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ I)
  rw [hI] at h
  exact h.trans (sum_norm_coordinateWords_le_of_gevreyPartialNorm b l.length hr Y hM)

theorem gevreyPartialNorm_tendsto (b n : ℕ) (r : ℝ)
    (Y : ℕ → List (Fin 3) → E) (Z : List (Fin 3) → E)
    (h : ∀ I, Tendsto (fun k => Y k I) atTop (𝓝 (Z I))) :
    Tendsto (fun k => gevreyPartialNorm b n r (Y k)) atTop (𝓝 (gevreyPartialNorm b n r Z)) := by
  unfold gevreyPartialNorm gevreyCoordinateNorm
  apply tendsto_finsetSum
  intro j _
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro I _
  apply Real.continuous_sqrt.continuousAt.tendsto.comp
  apply tendsto_finsetSum
  intro p _
  apply tendsto_finsetSum
  intro J _
  exact (h (List.ofFn J ++ List.ofFn I)).norm.pow 2

theorem gevreyPartialNorm_path_limit [NormedSpace ℝ E] (b n : ℕ) {T : ℝ}
    (r B : Icc (0:ℝ) T → ℝ)
    (Y : ℕ → List (Fin 3) → C(Icc (0:ℝ) T,E))
    (Z : List (Fin 3) → C(Icc (0:ℝ) T,E))
    (h : ∀ I, Tendsto (fun k => Y k I) atTop (𝓝 (Z I)))
    (hB : ∀ k t, gevreyPartialNorm b n (r t) (fun I => Y k I t) ≤ B t) :
    ∀ t, gevreyPartialNorm b n (r t) (fun I => Z I t) ≤ B t := by
  intro t
  letI : CompactSpace (Icc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hEval (I : List (Fin 3)) : Tendsto (fun k => Y k I t) atTop (𝓝 (Z I t)) :=
    ((ContinuousMap.evalCLM ℝ t).continuous.tendsto _).comp (h I)
  exact le_of_tendsto (gevreyPartialNorm_tendsto b n (r t) _ _ hEval)
    (Eventually.of_forall fun k => hB k t)

theorem gevreyCoordinateEnergy_of_bounded_partials (b : ℕ) {r B : ℝ} (hr : 0 ≤ r)
    (Y : List (Fin 3) → E) (h : ∀ n, gevreyPartialNorm b n r Y ≤ B) :
    let a (j : ℕ) := seedGevreyWeight r j*gevreyCoordinateNorm b j Y
    Summable a ∧ (∑' j, a j) ≤ B := by
  intro a
  have h₀ (j : ℕ) : 0 ≤ a j :=
    mul_nonneg (div_nonneg (pow_nonneg hr _) (sq_nonneg _)) (gevreyCoordinateNorm_nonneg b j Y)
  have hB : ∀ n, ∑ j ∈ Finset.range n, a j ≤ B := by
    intro n
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ n)) (fun j _ _ => h₀ j)).trans (h n)
  have hm := summable_of_sum_range_le h₀ hB
  exact ⟨hm,hm.tsum_le_of_sum_range_le hB⟩

end ChaplyginBlowup.Seed
