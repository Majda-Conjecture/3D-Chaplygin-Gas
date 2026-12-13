import ChaplyginBlowup.SoundProfileFiniteResidualCoefficientBudget

/-! Bound the residual cost by the common completed-profile budget.
For the first two residual time slices the shift is at most two, so the
radius is fixed and the finite coefficient count is paid independently
of the physical frequency. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

private theorem profileSum_le_card_mul {ι : Type*} (s : Finset ι) (F : ι → ℝ) (M : ℝ)
    (h : ∀ i ∈ s, F i ≤ M) : ∑ i ∈ s, F i ≤ (s.card:ℝ)*M := by
  calc
    _ ≤ ∑ _i ∈ s, M := sum_le_sum h
    _ = _ := by simp

set_option maxHeartbeats 6100000 in
theorem closedProfileResidualCoefficientCost_le_common
    (N n k : ℕ) {B : ℝ} (hB : 1 ≤ B) (C Hb : ℕ → ℝ) (HV H : ℕ → ℕ → ℝ)
    (hC : ∀ j ≤ k, 0 ≤ C j ∧ C j ≤ B) (hHb : ∀ j ≤ k, 0 ≤ Hb j ∧ Hb j ≤ B)
    (hHV : ∀ i ∈ Finset.Icc 1 N, ∀ j ≤ k, 0 ≤ HV i j ∧ HV i j ≤ B)
    (hH : ∀ i ∈ Finset.Icc 1 N, ∀ j ≤ k+1, 0 ≤ H i j ∧ H i j ≤ B) :
    closedProfileResidualCoefficientCost N n k C Hb HV H ≤
      (((N:ℝ)*(1+36*((k:ℝ)+1))) + (N:ℝ)^2*(18*((k:ℝ)+1)+18*((k:ℝ)+1)^2))*B^3 := by
  let K := Finset.Icc 1 N
  let ks := K.filter (fun i => i=n)
  let space := profileLevelPairs 1 N n
  let fast := profileLevelPairs 1 N (n+1)
  let S (i : ℕ) := H i (k+1)+36*(∑ j ∈ range (k+1), C j*H i (k-j))
  let L (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), HV ij.1 j*H ij.2 (k-j))
  let D (i j : ℕ) := ∑ u ∈ range (j+1), 3*(2*Hb u)*HV i (j-u)
  let F (ij : ℕ × ℕ) := ∑ j ∈ range (k+1), 3*D ij.1 j*H ij.2 (k-j)
  let k₁ : ℝ := (k:ℝ)+1
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hB2 : B^2 ≤ B^3 := by simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left hB (sq_nonneg B)
  have hB3 : B ≤ B^3 := by
    have h := mul_le_mul_of_nonneg_left hB hB₀
    exact (by simpa only [mul_one,pow_two] using h : B ≤ B^2).trans hB2
  have h2 {x y : ℝ} (hx : x ≤ B) (hy : y ≤ B) (hy₀ : 0 ≤ y) : x*y ≤ B^2 := by
    simpa only [pow_two] using mul_le_mul hx hy hy₀ hB₀
  have hIndex {j : ℕ} {ij : ℕ × ℕ} (hij : ij ∈ profileLevelPairs 1 N j) : ij.1 ∈ K ∧ ij.2 ∈ K :=
    mem_product.mp (mem_filter.mp hij).1
  have hCardK : K.card = N := by simp [K,Nat.card_Icc]
  have hCardPair {j : ℕ} : (profileLevelPairs 1 N j).card ≤ N^2 := by
    calc
      _ ≤ (K ×ˢ K).card := card_filter_le _ _
      _ = N^2 := by rw [card_product,hCardK,pow_two]
  have hSlow (i : ℕ) (hi : i ∈ ks) : S i ≤ (1+36*k₁)*B^3 := by
    have hi' : i ∈ K := (mem_filter.mp hi).1
    have hTerm (j : ℕ) (hj : j ∈ range (k+1)) : C j*H i (k-j) ≤ B^3 := by
      have hCj := hC j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      have hHj := hH i hi' (k-j) (le_trans (Nat.sub_le _ _) (Nat.le_succ _))
      exact (h2 hCj.2 hHj.2 hHj.1).trans hB2
    have hSum := profileSum_le_card_mul (range (k+1)) (fun j => C j*H i (k-j)) (B^3) hTerm
    have hSum' : (∑ j ∈ range (k+1), C j*H i (k-j)) ≤ k₁*B^3 := by
      simpa only [k₁,card_range,Nat.cast_add,Nat.cast_one] using hSum
    calc
      _ ≤ B^3+36*(k₁*B^3) := add_le_add ((hH i hi' _ le_rfl).2.trans hB3)
        (mul_le_mul_of_nonneg_left hSum' (by norm_num))
      _ = _ := by ring
  have hSpace (ij : ℕ × ℕ) (hij : ij ∈ space) : L ij ≤ (18*k₁)*B^3 := by
    obtain ⟨hi,hj⟩ := hIndex hij
    have hSum := profileSum_le_card_mul (range (k+1)) (fun j => HV ij.1 j*H ij.2 (k-j)) (B^3) (fun j hj' => by
      have hVj := hHV ij.1 hi j (Nat.lt_succ_iff.mp (mem_range.mp hj'))
      have hHj := hH ij.2 hj (k-j) ((Nat.sub_le _ _).trans (Nat.le_succ _))
      exact (h2 hVj.2 hHj.2 hHj.1).trans hB2)
    have hSum' : (∑ j ∈ range (k+1), HV ij.1 j*H ij.2 (k-j)) ≤ k₁*B^3 := by
      simpa only [k₁,card_range,Nat.cast_add,Nat.cast_one] using hSum
    exact (mul_le_mul_of_nonneg_left hSum' (by norm_num)).trans_eq (by dsimp only [k₁]; ring)
  have hFast (ij : ℕ × ℕ) (hij : ij ∈ fast) : F ij ≤ (18*k₁^2)*B^3 := by
    obtain ⟨hi,hj⟩ := hIndex hij
    have hD (j : ℕ) (hj' : j ≤ k) : D ij.1 j ≤ 6*k₁*B^2 := by
      have hSum := profileSum_le_card_mul (range (j+1)) (fun u => 3*(2*Hb u)*HV ij.1 (j-u)) (6*B^2)
        (fun u hu => by
          have hBu := hHb u ((Nat.lt_succ_iff.mp (mem_range.mp hu)).trans hj')
          have hV := hHV ij.1 hi (j-u) ((Nat.sub_le _ _).trans hj')
          have h := mul_le_mul_of_nonneg_left (h2 hBu.2 hV.2 hV.1) (by norm_num : (0:ℝ) ≤ 6)
          exact le_of_eq_of_le (by ring) h)
      have hLen : ((j:ℝ)+1) ≤ k₁ := by
        have h : (j:ℝ) ≤ k := by exact_mod_cast hj'
        dsimp only [k₁]
        linarith only [h]
      calc
        _ ≤ ((j:ℝ)+1)*(6*B^2) := by simpa only [D,card_range,Nat.cast_add,Nat.cast_one] using hSum
        _ ≤ k₁*(6*B^2) := mul_le_mul_of_nonneg_right hLen (by positivity)
        _ = _ := by ring
    have hTerm (j : ℕ) (hj' : j ∈ range (k+1)) : 3*D ij.1 j*H ij.2 (k-j) ≤ (18*k₁)*B^3 := by
      have h := hH ij.2 hj (k-j) ((Nat.sub_le _ _).trans (Nat.le_succ _))
      have hprod := mul_le_mul (hD j (Nat.lt_succ_iff.mp (mem_range.mp hj'))) h.2 h.1
        (by dsimp only [k₁]; positivity : 0 ≤ 6*k₁*B^2)
      calc
        _ = 3*(D ij.1 j*H ij.2 (k-j)) := by ring
        _ ≤ 3*((6*k₁*B^2)*B) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = _ := by ring
    have hSum := profileSum_le_card_mul (range (k+1)) (fun j => 3*D ij.1 j*H ij.2 (k-j)) ((18*k₁)*B^3) hTerm
    calc
      _ ≤ k₁*((18*k₁)*B^3) := by simpa only [F,k₁,card_range,Nat.cast_add,Nat.cast_one] using hSum
      _ = _ := by ring
  have hCast (s : Finset (ℕ × ℕ)) (hs : s.card ≤ N^2) : (s.card:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hs
  have hScard : (ks.card:ℝ) ≤ N := by exact_mod_cast (card_filter_le K (fun i => i=n)).trans_eq hCardK
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have bS := (profileSum_le_card_mul ks S _ hSlow).trans (mul_le_mul_of_nonneg_right hScard (by positivity))
  have bL := (profileSum_le_card_mul space L _ hSpace).trans
    (mul_le_mul_of_nonneg_right (hCast space hCardPair) (by positivity))
  have bF := (profileSum_le_card_mul fast F _ hFast).trans
    (mul_le_mul_of_nonneg_right (hCast fast hCardPair) (by positivity))
  exact (add_le_add (add_le_add bS bL) bF).trans_eq (by dsimp only [k₁]; ring)

set_option maxHeartbeats 5500000 in
theorem closedProfileNormalizedResidualCost_le_common
    (N k : ℕ) (hk : k ≤ 1) {B : ℝ} (hB : 1 ≤ B) (C Hb : ℕ → ℝ) (HV H : ℕ → ℕ → ℝ)
    (hC : ∀ j ≤ k, 0 ≤ C j ∧ C j ≤ B) (hHb : ∀ j ≤ k, 0 ≤ Hb j ∧ Hb j ≤ B)
    (hHV : ∀ i ∈ Finset.Icc 1 N, ∀ j ≤ k, 0 ≤ HV i j ∧ HV i j ≤ B)
    (hH : ∀ i ∈ Finset.Icc 1 N, ∀ j ≤ k+1, 0 ≤ H i j ∧ H i j ≤ B) :
    (∑ n ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N n k C Hb HV H) ≤
      (((N:ℝ)+1)*(73*(N:ℝ)+108*(N:ℝ)^2))*B^3 := by
  have hB₀ := zero_le_one.trans hB
  have hK : (k:ℝ)+1 ≤ 2 := by
    have h : (k:ℝ) ≤ 1 := by exact_mod_cast hk
    linarith only [h]
  have hK0 : 0 ≤ (k:ℝ)+1 := by positivity
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hTerm (n : ℕ) : closedProfileResidualCoefficientCost N n k C Hb HV H ≤ (73*(N:ℝ)+108*(N:ℝ)^2)*B^3 := by
    refine (closedProfileResidualCoefficientCost_le_common N n k hB C Hb HV H hC hHb hHV hH).trans ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB₀ _)
    have hKK := pow_le_pow_left₀ hK0 hK 2
    have h1 : 1+36*((k:ℝ)+1) ≤ 73 := by linarith only [hK]
    have h2 : 18*((k:ℝ)+1)+18*((k:ℝ)+1)^2 ≤ 108 := by linarith only [hK,hKK]
    simpa only [mul_comm] using add_le_add (mul_le_mul_of_nonneg_left h1 hN0)
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg (N:ℝ)))
  have hCount : (Finset.Icc N (2*N)).card = N+1 := by rw [Nat.card_Icc]; omega
  have hSum := profileSum_le_card_mul (Finset.Icc N (2*N)) _ _ (fun n _ => hTerm n)
  exact hSum.trans_eq (by rw [hCount,Nat.cast_add,Nat.cast_one]; ring)

theorem exists_closedProfileNormalizedResidual_shift_bound :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (N k m : ℕ), k ≤ 1 → ∀ {B A r θ : ℝ},
      1 ≤ B → 0 ≤ A → 1 ≤ r → 0 < θ → θ ≤ 1 →
      ∀ (C Hb : ℕ → ℝ) (HV H : ℕ → ℕ → ℝ),
      (∀ j ≤ k, 0 ≤ C j ∧ C j ≤ B) → (∀ j ≤ k, 0 ≤ Hb j ∧ Hb j ≤ B) →
      (∀ i ∈ Finset.Icc 1 N, ∀ j ≤ k, 0 ≤ HV i j ∧ HV i j ≤ B) →
      (∀ i ∈ Finset.Icc 1 N, ∀ j ≤ k+1, 0 ≤ H i j ∧ H i j ≤ B) →
      (∑ n ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N n k C Hb HV H)*weight (m+k+1) A r ≤
        ((((N:ℝ)+1)*(73*(N:ℝ)+108*(N:ℝ)^2))*B^3*r^2*
          Real.exp (Cs*(1+A)*3^16*(θ⁻¹)^15))*weight m (A+θ*(1+A)) r := by
  obtain ⟨Cs,hCs,hShift⟩ := lemma_3_4
  refine ⟨Cs,hCs,?_⟩
  intro N k m hk B A r θ hB hA hr hθ hθ₁ C Hb HV H hC hHb hHV hH
  let count := (((N:ℝ)+1)*(73*(N:ℝ)+108*(N:ℝ)^2))*B^3
  have hB₀ := zero_le_one.trans hB
  have hr₀ := zero_le_one.trans hr
  have hn : 0 ≤ count := by dsimp only [count]; positivity
  have hc := closedProfileNormalizedResidualCost_le_common N k hk hB C Hb HV H hC hHb hHV hH
  have hL : k+1 ≤ 2 := Nat.succ_le_succ hk
  have hL' : 1+((k+1:ℕ):ℝ) ≤ 3 := by
    have h : ((k+1:ℕ):ℝ) ≤ 2 := by exact_mod_cast hL
    linarith only [h]
  have he₁ : 0 ≤ (1:ℝ)+((k+1:ℕ):ℝ) := by positivity
  have he₂ := pow_le_pow_left₀ he₁ hL' 16
  have he : Real.exp (Cs*(1+A)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15) ≤
      Real.exp (Cs*(1+A)*3^16*(θ⁻¹)^15) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₂ (by positivity)) (by positivity))
  have hW := (hShift m (k+1) A 0 r θ hA (le_refl 0) hr hθ hθ₁).1
  have hNorm : weight (m+k+1) A r ≤
      r^2 * Real.exp (Cs*(1+A)*3^16*(θ⁻¹)^15) * weight m (A+θ*(1+A)) r := by
    have hLw : 0 ≤ weight m (A+θ*(1+A)) r := by unfold weight; positivity
    have h := mul_le_mul (pow_le_pow_right₀ hr hL) he (Real.exp_nonneg _) (pow_nonneg hr₀ _)
    exact (by simpa only [zero_mul,Real.exp_zero,one_mul,add_zero,Nat.add_assoc] using hW :
      weight (m+k+1) A r ≤ r^(k+1)*Real.exp (Cs*(1+A)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15)*
        weight m (A+θ*(1+A)) r).trans (mul_le_mul_of_nonneg_right h hLw)
  calc
    _ ≤ count * weight (m+k+1) A r := mul_le_mul_of_nonneg_right hc (by unfold weight; positivity)
    _ ≤ count*(r^2*Real.exp (Cs*(1+A)*3^16*(θ⁻¹)^15)*weight m (A+θ*(1+A)) r) :=
      mul_le_mul_of_nonneg_left hNorm hn
    _ = _ := by dsimp only [count]; ring

end ChaplyginBlowup.Acoustic
