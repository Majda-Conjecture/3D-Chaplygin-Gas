import ChaplyginBlowup.GevreyEnergyWeights

/-! The finite sum in the symmetric Gevrey energy estimate is controlled
uniformly in its truncation order by the coefficient norm times a radius
derivative of the energy. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Seed

def seedGevreyWeight (r : ℝ) (n : ℕ) : ℝ := r^n/(n.factorial:ℝ)^2

set_option maxHeartbeats 6000000 in
private theorem commutator_weight_le {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    {r : ℝ} (hr : 0 ≤ r) :
    seedGevreyWeight r m*(m.choose j:ℝ) ≤
      seedGevreyWeight r (j-1)*((m-j+1:ℕ):ℝ)*seedGevreyWeight r (m-j+1) := by
  let l := m-j+1
  have h := gevrey_commutator_factor hj hjm
  change (m.choose j:ℝ)*(((j-1).factorial:ℝ)^2*(l.factorial:ℝ)^2)/(m.factorial:ℝ)^2 ≤ (l:ℝ) at h
  have he : j-1+l = m := by omega
  have hR := mul_le_mul_of_nonneg_left h
    (show 0 ≤ r^m/(((j-1).factorial:ℝ)^2*(l.factorial:ℝ)^2) by positivity)
  have hfac₁ : ((j-1).factorial:ℝ) ≠ 0 := by positivity
  have hfac₂ : (l.factorial:ℝ) ≠ 0 := by positivity
  have hL : r^m/(((j-1).factorial:ℝ)^2*(l.factorial:ℝ)^2) *
      ((m.choose j:ℝ)*(((j-1).factorial:ℝ)^2*(l.factorial:ℝ)^2)/(m.factorial:ℝ)^2)
      = seedGevreyWeight r m*(m.choose j:ℝ) := by
    unfold seedGevreyWeight
    field_simp [hfac₁,hfac₂]
  have hRight :
      r^m/(((j-1).factorial:ℝ)^2*(l.factorial:ℝ)^2)*(l:ℝ) =
      seedGevreyWeight r (j-1)*(l:ℝ)*seedGevreyWeight r l := by
    rw [← he,pow_add]
    unfold seedGevreyWeight
    field_simp [hfac₁,hfac₂]
  rw [hL,hRight] at hR
  exact hR

set_option maxHeartbeats 7300000 in
private theorem sum_triangular_products_le (n : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ m ∈ range (n+1), ∑ j ∈ Icc 1 m, a (j-1)*b (m-j+1)) ≤
      (∑ i ∈ range (n+1), a i)*(∑ l ∈ range (n+1), b l) := by
  let T := (range (n+1)).sigma (fun m => Icc 1 m)
  let K := (range (n+1)).product (range (n+1))
  let toPair (p : Σ _ : ℕ, ℕ) : ℕ × ℕ := (p.2-1,p.1-p.2+1)
  let f (p : ℕ × ℕ) := a p.1 * b p.2
  have hMem (p : Σ _ : ℕ, ℕ) (hp : p ∈ T) : p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 := by
    have h := mem_sigma.1 hp
    exact ⟨Nat.le_of_lt_succ (mem_range.mp h.1),(mem_Icc.1 h.2).1,(mem_Icc.1 h.2).2⟩
  have hSubset : T.image toPair ⊆ K := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hx
    obtain ⟨hn,hj,hm⟩ := hMem p hp
    exact mem_product.2 ⟨mem_range.2 (by dsimp only [toPair]; omega),
      mem_range.2 (by dsimp only [toPair]; omega)⟩
  have hInj : Set.InjOn toPair T := by
    intro p hp q hq he
    obtain ⟨m,j⟩ := p
    obtain ⟨m',j'⟩ := q
    have hP := hMem ⟨m,j⟩ hp
    have hQ := hMem ⟨m',j'⟩ hq
    dsimp only at hP hQ
    have e₁ : j-1 = j'-1 := congrArg Prod.fst he
    have e₂ : m-j+1 = m'-j'+1 := congrArg Prod.snd he
    have hj : j = j' := by omega
    have hm : m = m' := by omega
    subst m'
    subst j'
    rfl
  calc
    _ = ∑ p ∈ T, f (toPair p) := by
      change _ = ∑ p ∈ (range (n+1)).sigma (fun m => Icc 1 m), f (toPair p)
      rw [Finset.sum_sigma']
    _ = ∑ p ∈ T.image toPair, f p := (Finset.sum_image (f := f) hInj).symm
    _ ≤ ∑ p ∈ K, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun p _ _ => mul_nonneg (ha p.1) (hb p.2))
    _ = _ := by
      change (∑ p ∈ (range (n+1)) ×ˢ (range (n+1)), a p.1*b p.2) = _
      exact (Finset.sum_product _ _ f).trans (Finset.sum_mul_sum _ _ a b).symm

theorem gevrey_finite_commutator_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (A Y : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hy : ∀ i, 0 ≤ Y i) :
    (∑ m ∈ range (n+1), ∑ j ∈ Icc 1 m,
        seedGevreyWeight r m*(m.choose j:ℝ)*A (j-1)*Y (m-j+1)) ≤
      (∑ k ∈ range (n+1), seedGevreyWeight r k*A k) *
        (∑ l ∈ range (n+1), (l:ℝ)*seedGevreyWeight r l*Y l) := by
  let a (k : ℕ) := seedGevreyWeight r k*A k
  let b (l : ℕ) := (l:ℝ)*seedGevreyWeight r l*Y l
  have hn (k : ℕ) : 0 ≤ seedGevreyWeight r k := by unfold seedGevreyWeight; positivity
  have hTriangle := sum_triangular_products_le n a b
    (fun k => mul_nonneg (hn k) (ha k))
    (fun l => mul_nonneg (mul_nonneg (Nat.cast_nonneg l) (hn l)) (hy l))
  refine le_trans ?_ hTriangle
  apply Finset.sum_le_sum
  intro m _
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.1 hj
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (commutator_weight_le h₁ h₂ hr) (ha (j-1)))
    (hy (m-j+1))
  exact h.trans_eq (by dsimp only [a,b]; ring)

end ChaplyginBlowup.Seed
