import ChaplyginBlowup.SoundProfileActualMeanFromNormalizedWords

/-! Count the actual pairs and time splits in the mean forcing of
Proposition 5.3, including the incoming acoustic/leading-wave coupling. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Finset

/-- The coefficient of the common derivative weight for the actual mean
source, after the one total-order shift has been factored out. -/
def closedMeanSourceUniformWordCap (n q : ℕ) (Peak : ℝ)
    (Bphase : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ) : ℝ :=
  let C (i j : ℕ) := (if i=n then 0 else Hm i j)+Peak*Hu i j
  let phase (a : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(a*Bphase l)*C i (j-l)
  let angle (a : ℝ) (i l k : ℕ) := ∑ j ∈ range (k+1), 3*phase a i j*C l (k-j)
  let cost (k : ℕ) :=
    (∑ ij ∈ profileLevelPairs 1 (n-1) n, 18*∑ j ∈ range (k+1), C ij.1 j*C ij.2 (k-j))+
    (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angle 2 ij.1 ij.2 k)+angle 1 n 1 k
  ∑ k ∈ range (q+1), cost k

private theorem sum_le_card_mul {ι : Type*} (s : Finset ι) (F : ι → ℝ) (M : ℝ)
    (h : ∀ i ∈ s, F i ≤ M) : ∑ i ∈ s, F i ≤ (s.card:ℝ)*M := by
  calc
    _ ≤ ∑ _i ∈ s, M := sum_le_sum h
    _ = _ := by simp

/-- Count both quadratic pair families and the one additional fast term
with the incoming acoustic profile. -/
theorem closedMeanSourceUniformWordCap_le {n q : ℕ} {Peak B : ℝ}
    {Bphase : ℕ → ℝ} {Hm Hu : ℕ → ℕ → ℝ} (hB : 1 ≤ B)
    (hPhase : ∀ j ≤ q, 0 ≤ Bphase j ∧ Bphase j ≤ B)
    (hProfiles : ∀ i ∈ Icc 1 n, ∀ j ≤ q,
      let c := (if i=n then 0 else Hm i j)+Peak*Hu i j
      0 ≤ c ∧ c ≤ B) (hn : 1 ≤ n) :
    closedMeanSourceUniformWordCap n q Peak Bphase Hm Hu ≤
      36*((q:ℝ)+1)^3*((n:ℝ)^2+1)*B^3 := by
  unfold closedMeanSourceUniformWordCap
  dsimp only
  let C (i j : ℕ) := (if i=n then 0 else Hm i j)+Peak*Hu i j
  let phase (a : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(a*Bphase l)*C i (j-l)
  let angle (a : ℝ) (i l k : ℕ) := ∑ j ∈ range (k+1), 3*phase a i j*C l (k-j)
  let Q : ℝ := (q:ℝ)+1
  let L : ℝ := (n:ℝ)^2
  have hB₀ := zero_le_one.trans hB
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg q)
  have hL : 0 ≤ L := sq_nonneg _
  have hRange {k : ℕ} (hk : k ≤ q) : ((range (k+1)).card : ℝ) ≤ Q := by
    simpa [Q] using (show (k:ℝ)+1 ≤ (q:ℝ)+1 by exact_mod_cast Nat.add_le_add_right hk 1)
  have hSub {lo total : ℕ} (hlo : 1 ≤ lo) {ij : ℕ × ℕ} (hij : ij ∈ profileLevelPairs lo (n-1) total) :
      ij.1 ∈ Icc 1 n ∧ ij.2 ∈ Icc 1 n := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
    exact ⟨mem_Icc.mpr ⟨hlo.trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (Nat.sub_le ..)⟩,
      mem_Icc.mpr ⟨hlo.trans (mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.sub_le ..)⟩⟩
  have hCard {lo total : ℕ} (hlo : 1 ≤ lo) : ((profileLevelPairs lo (n-1) total).card:ℝ) ≤ L := by
    have hsub : profileLevelPairs lo (n-1) total ⊆ Icc 1 n ×ˢ Icc 1 n :=
      fun _ hij => mem_product.mpr (hSub hlo hij)
    have hcard := card_le_card hsub
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hcard
    simpa only [L,pow_two] using (show ((profileLevelPairs lo (n-1) total).card:ℝ) ≤ (n:ℝ)*n by exact_mod_cast hcard)
  have hSlow {i l k : ℕ} (hi : i ∈ Icc 1 n) (hl : l ∈ Icc 1 n) (hk : k ≤ q) :
      (18*∑ j ∈ range (k+1), C i j*C l (k-j)) ≤ 18*Q*B^2 := by
    have hsum := sum_le_card_mul (range (k+1)) _ (B^2) (fun j hj => by
      have hj' := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk
      have hkj := (Nat.sub_le k j).trans hk
      exact (mul_le_mul (hProfiles i hi j hj').2 (hProfiles l hl (k-j) hkj).2
        (hProfiles l hl (k-j) hkj).1 hB₀).trans_eq (pow_two B).symm)
    calc
      _ ≤ 18*(((range (k+1)).card:ℝ)*B^2) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 18*(Q*B^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRange hk) (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hPhaseCost {a : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2) {i k : ℕ} (hi : i ∈ Icc 1 n) (hk : k ≤ q) :
      phase a i k ≤ 6*Q*B^2 := by
    have hsum := sum_le_card_mul (range (k+1)) _ (6*B^2) (fun j hj => by
      have hj' := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk
      have hkj := (Nat.sub_le k j).trans hk
      have h₁ := hPhase j hj'
      have h₂ := hProfiles i hi (k-j) hkj
      calc
        3*(a*Bphase j)*C i (k-j) ≤ 3*(2*B)*B := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul ha₂ h₁.2 h₁.1 zero_le_two)
            (by norm_num)) h₂.2 h₂.1 (by positivity)
        _ = _ := by ring)
    calc
      _ ≤ ((range (k+1)).card:ℝ)*(6*B^2) := hsum
      _ ≤ Q*(6*B^2) := mul_le_mul_of_nonneg_right (hRange hk) (by positivity)
      _ = _ := by ring
  have hFast {a : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2) {i l k : ℕ}
      (hi : i ∈ Icc 1 n) (hl : l ∈ Icc 1 n) (hk : k ≤ q) :
      angle a i l k ≤ 18*Q^2*B^3 := by
    have hsum := sum_le_card_mul (range (k+1)) _ (18*Q*B^3) (fun j hj => by
      have hj' := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk
      have hkj := (Nat.sub_le k j).trans hk
      have h₁ := hPhaseCost ha ha₂ hi hj'
      have h₂ := hProfiles l hl (k-j) hkj
      calc
        3*phase a i j*C l (k-j) ≤ 3*(6*Q*B^2)*B := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂.2 h₂.1 (by positivity)
        _ = _ := by ring)
    calc
      _ ≤ ((range (k+1)).card:ℝ)*(18*Q*B^3) := hsum
      _ ≤ Q*(18*Q*B^3) := mul_le_mul_of_nonneg_right (hRange hk) (by positivity)
      _ = _ := by ring
  have hLevel {k : ℕ} (hk : k ∈ range (q+1)) :
      (∑ ij ∈ profileLevelPairs 1 (n-1) n, 18*∑ j ∈ range (k+1), C ij.1 j*C ij.2 (k-j))+
      (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angle 2 ij.1 ij.2 k)+angle 1 n 1 k ≤
        36*Q^2*(L+1)*B^3 := by
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hs := sum_le_card_mul (profileLevelPairs 1 (n-1) n) _ (18*Q*B^2) (fun ij hij =>
      let ⟨hi,hl⟩ := hSub le_rfl hij; hSlow hi hl hk')
    have hf := sum_le_card_mul (profileLevelPairs 2 (n-1) (n+1)) _ (18*Q^2*B^3) (fun ij hij =>
      let ⟨hi,hl⟩ := hSub (by decide) hij; hFast (by norm_num) le_rfl hi hl hk')
    have hg := hFast (by norm_num : 0 ≤ (1:ℝ)) (by norm_num) (mem_Icc.mpr ⟨hn,le_rfl⟩)
      (mem_Icc.mpr ⟨le_rfl,hn⟩) hk'
    calc
      _ ≤ L*(18*Q*B^2)+L*(18*Q^2*B^3)+18*Q^2*B^3 := by
        exact add_le_add (add_le_add (hs.trans (mul_le_mul_of_nonneg_right (hCard le_rfl) (by positivity)))
          (hf.trans (mul_le_mul_of_nonneg_right (hCard (by decide)) (by positivity)))) hg
      _ ≤ L*(18*Q^2*B^3)+L*(18*Q^2*B^3)+18*Q^2*B^3 := by
        gcongr
        · simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 2 by decide)
        · exact (show 2 ≤ (3:ℕ) by decide)
      _ ≤ 36*Q^2*(L+1)*B^3 := by nlinarith only [mul_nonneg (sq_nonneg Q) (pow_nonneg hB₀ 3)]
  calc
    _ ≤ ((range (q+1)).card:ℝ)*(36*Q^2*(L+1)*B^3) := sum_le_card_mul _ _ _ (fun _ hk => hLevel hk)
    _ = _ := by simp only [Q,L,card_range,Nat.cast_add,Nat.cast_one]; ring

end ChaplyginBlowup.Acoustic
