import ChaplyginBlowup.SoundProfileUniformAcousticStageInput
import ChaplyginBlowup.SoundProfileRecurrenceExponentialCost

/-! Pay the actual longitudinal source. The only input evaluated at the
extra time grade is the incoming longitudinal profile. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

private theorem profileLevelPairs_card_le {lo n total : ℕ} (hlo : 1 ≤ lo) :
    (profileLevelPairs lo (n-1) total).card ≤ n^2 := by
  have hsub : profileLevelPairs lo (n-1) total ⊆ Icc 1 n ×ˢ Icc 1 n := by
    intro ij hij
    rcases mem_filter.mp hij with ⟨hPair,_⟩
    obtain ⟨hi,hj⟩ := mem_product.mp hPair
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hlo.trans hi₁,hi₂.trans (Nat.sub_le _ _)⟩,
      mem_Icc.mpr ⟨hlo.trans hj₁,hj₂.trans (Nat.sub_le _ _)⟩⟩
  have h := card_le_card hsub
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at h
  simpa only [pow_two] using h

private theorem sum_le_common {ι : Type*} (s : Finset ι) (F : ι → ℝ) {D : ℝ}
    (h : ∀ i ∈ s, F i ≤ D) :
    (∑ i ∈ s, F i) ≤ (s.card:ℝ)*D := by
  exact (sum_le_sum h).trans_eq (by simp only [sum_const,nsmul_eq_mul])

set_option maxHeartbeats 15000000 in
theorem closedAcousticInputUniformWordCap_le_exp {n q : ℕ} {U : ℝ} (hU : 1 ≤ U)
    {Cz B Hp Hκ : ℕ → ℝ} {C D H : ℕ → ℕ → ℝ}
    (hBase : ∀ k ≤ q, (0 ≤ Cz k ∧ Cz k ≤ Real.exp U) ∧ (0 ≤ B k ∧ B k ≤ Real.exp U) ∧
      (0 ≤ Hκ k ∧ Hκ k ≤ Real.exp U))
    (hP : ∀ k ≤ q+1, 0 ≤ Hp k ∧ Hp k ≤ Real.exp U)
    (hEarlier : ∀ i ∈ Icc 1 (n-1), ∀ k ≤ q,
      (0 ≤ C i k ∧ C i k ≤ Real.exp U) ∧ (0 ≤ D i k ∧ D i k ≤ Real.exp U) ∧
        (0 ≤ H i k ∧ H i k ≤ Real.exp U)) :
    closedAcousticInputUniformWordCap n q Cz B C D H Hp Hκ ≤
      Real.exp ((240+2*(n:ℝ)+3*((q:ℝ)+1))*U) := by
  let E := Real.exp U
  let Q := (q:ℝ)+1
  let L := (n:ℝ)^2
  have hU₀ := zero_le_one.trans hU
  have hE := Real.one_le_exp hU₀
  have hE₀ := zero_le_one.trans hE
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg q)
  have hQ₀ := zero_le_one.trans hQ
  have hL : 0 ≤ L := sq_nonneg _
  have hDom (k : ℕ) (hk : k ≤ q) :
      acousticInputStageWordCost n k Cz B C D H Hp Hκ ≤ 200*Q^2*(L+1)*E^3 := by
    have hRange {j : ℕ} (hj : j ≤ q) : ((range (j+1)).card:ℝ) ≤ Q := by
      simpa only [Q,card_range,Nat.cast_add,Nat.cast_one] using
        add_le_add (show (j:ℝ) ≤ (q:ℝ) by exact_mod_cast hj) (le_refl (1:ℝ))
    have hProd (j : ℕ) (hj : j ≤ q) {F G : ℕ → ℝ}
        (hF : ∀ s ≤ j, F s ≤ E) (hG : ∀ s ≤ j, 0 ≤ G s ∧ G s ≤ E) :
        (∑ s ∈ range (j+1), F s*G (j-s)) ≤ Q*E^2 := by
      refine (sum_le_common _ _ (D := E^2) ?_).trans (mul_le_mul_of_nonneg_right (hRange hj) (sq_nonneg _))
      intro s hs
      obtain ⟨hg,hg'⟩ := hG (j-s) (Nat.sub_le _ _)
      simpa only [pow_two] using mul_le_mul (hF s (Nat.le_of_lt_succ (mem_range.mp hs))) hg' hg hE₀
    have hBounds {lo total : ℕ} (hlo : 1 ≤ lo) {ij : ℕ × ℕ}
        (hij : ij ∈ profileLevelPairs lo (n-1) total) : ij.1 ∈ Icc 1 (n-1) ∧ ij.2 ∈ Icc 1 (n-1) := by
      obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
      obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      exact ⟨mem_Icc.mpr ⟨hlo.trans hi₁,hi₂⟩,mem_Icc.mpr ⟨hlo.trans hj₁,hj₂⟩⟩
    have hCount {lo total : ℕ} (hlo : 1 ≤ lo) : ((profileLevelPairs lo (n-1) total).card:ℝ) ≤ L := by
      have h := profileLevelPairs_card_le (n := n) (total := total) hlo
      change ((profileLevelPairs lo (n-1) total).card:ℝ) ≤ (n:ℝ)^2
      exact_mod_cast h
    let slow (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), C ij.2 j*H ij.1 (k-j))+
      18*(∑ j ∈ range (k+1), D ij.1 j*H ij.2 (k-j))
    let phase (i j : ℕ) := ∑ l ∈ range (j+1), 3*(2*B l)*C i (j-l)
    let fast (ij : ℕ × ℕ) := ∑ j ∈ range (k+1), 3*phase ij.1 j*H ij.2 (k-j)
    have hSlow (ij : ℕ × ℕ) (hij : ij ∈ profileLevelPairs 1 (n-1) n) : slow ij ≤ 36*Q*E^2 := by
      obtain ⟨hi,hj⟩ := hBounds le_rfl hij
      have h₁ := hProd k hk (F := C ij.2) (G := H ij.1)
        (fun j hj' => (hEarlier _ hj j (hj'.trans hk)).1.2)
        (fun j hj' => (hEarlier _ hi j (hj'.trans hk)).2.2)
      have h₂ := hProd k hk (F := D ij.1) (G := H ij.2)
        (fun j hj' => (hEarlier _ hi j (hj'.trans hk)).2.1.2)
        (fun j hj' => (hEarlier _ hj j (hj'.trans hk)).2.2)
      dsimp only [slow]
      linarith only [h₁,h₂]
    have hPhase (i : ℕ) (hi : i ∈ Icc 1 (n-1)) (j : ℕ) (hj : j ≤ k) : phase i j ≤ 6*Q*E^2 := by
      have hjq := hj.trans hk
      have h := hProd j hjq (F := B) (G := C i) (fun l hl => (hBase l (hl.trans hjq)).2.1.2)
        (fun l hl => (hEarlier i hi l (hl.trans hjq)).1)
      calc
        _ = 6*(∑ l ∈ range (j+1), B l*C i (j-l)) := by
          dsimp only [phase]
          rw [mul_sum]
          exact sum_congr rfl (fun _ _ => by ring)
        _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (6:ℝ))).trans_eq (by ring)
    have hFast (ij : ℕ × ℕ) (hij : ij ∈ profileLevelPairs 2 (n-1) (n+1)) : fast ij ≤ 18*Q^2*E^3 := by
      obtain ⟨hi,hj⟩ := hBounds (by decide : 1 ≤ 2) hij
      have hTerm (j : ℕ) (hjk : j ∈ range (k+1)) : 3*phase ij.1 j*H ij.2 (k-j) ≤ 18*Q*E^3 := by
        obtain ⟨h₀,h₁⟩ := (hEarlier _ hj (k-j) ((Nat.sub_le _ _).trans hk)).2.2
        have h₂ := hPhase _ hi j (Nat.le_of_lt_succ (mem_range.mp hjk))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h₁ h₀ (by positivity)).trans_eq (by ring)
      have h := (sum_le_common _ _ hTerm).trans (mul_le_mul_of_nonneg_right (hRange hk) (by positivity))
      exact h.trans_eq (by ring)
    have hSlowSum := (sum_le_common _ _ hSlow).trans
      (mul_le_mul_of_nonneg_right (hCount (total := n) le_rfl) (by positivity))
    have hFastSum := (sum_le_common _ _ hFast).trans
      (mul_le_mul_of_nonneg_right (hCount (total := n+1) (by decide : 1 ≤ 2)) (by positivity))
    have hZP := hProd k hk (F := Cz) (G := Hp) (fun j hj => (hBase j (hj.trans hk)).1.2)
      (fun j hj => hP j ((hj.trans hk).trans (Nat.le_succ _)))
    have hZK := hProd k hk (F := Cz) (G := Hκ) (fun j hj => (hBase j (hj.trans hk)).1.2)
      (fun j hj => (hBase j (hj.trans hk)).2.2)
    have hE₂ : E ≤ E^2 := by simpa only [pow_two] using le_mul_of_one_le_right hE₀ hE
    have hEQ : Q*E^2 ≤ Q^2*E^3 := by
      have hQ₂ : Q ≤ Q^2 := by simpa only [pow_two] using le_mul_of_one_le_right hQ₀ hQ
      have hE₃ : E^2 ≤ E^3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hE
      exact mul_le_mul hQ₂ hE₃ (sq_nonneg _) (sq_nonneg _)
    have hE' : E ≤ Q^2*E^3 := hE₂.trans ((le_mul_of_one_le_left (sq_nonneg E) hQ).trans hEQ)
    have hLEQ := mul_le_mul_of_nonneg_left hEQ hL
    have hExtra := (hP (k+1) (Nat.succ_le_succ hk)).2
    change (Hp (k+1)+36*(∑ j ∈ range (k+1), Cz j*Hp (k-j)))+
      2*((∑ ij ∈ profileLevelPairs 1 (n-1) n, slow ij)+∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), fast ij)+
      54*(∑ j ∈ range (k+1), Cz j*Hκ (k-j)) ≤ _
    nlinarith only [hExtra.trans hE',hZP.trans hEQ,hZK.trans hEQ,hSlowSum,hFastSum,hLEQ,
      show 0 ≤ Q^2*E^3 by positivity,show 0 ≤ L*(Q^2*E^3) by positivity]
  have hCap : closedAcousticInputUniformWordCap n q Cz B C D H Hp Hκ ≤ 200*Q^3*(L+1)*E^3 := by
    unfold closedAcousticInputUniformWordCap
    have h := sum_le_common (range (q+1)) (fun j => max 0 (acousticInputStageWordCost n j Cz B C D H Hp Hκ))
      (fun j hj => max_le (by positivity : 0 ≤ 200*Q^2*(L+1)*E^3) (hDom j (Nat.le_of_lt_succ (mem_range.mp hj))))
    refine h.trans_eq ?_
    simp only [card_range,Nat.cast_add,Nat.cast_one]
    dsimp only [Q]
    ring
  have hQExp : Q^3 ≤ Real.exp (3*Q) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hQ₀ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp Q)) _
  have hLExp : L+1 ≤ Real.exp (2*(n:ℝ)+1) := by
    have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hSq : L ≤ Real.exp (2*(n:ℝ)) := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ hn₀ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (n:ℝ))) _
    calc
      _ ≤ Real.exp (2*(n:ℝ))+Real.exp (2*(n:ℝ)) := add_le_add hSq (Real.one_le_exp (by positivity))
      _ = Real.exp (2*(n:ℝ))*2 := by ring
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_nonneg _)
  have hEExp : E^3 = Real.exp (3*U) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  refine hCap.trans ?_
  rw [hEExp]
  calc
    _ ≤ Real.exp 200*Real.exp (3*Q)*Real.exp (2*(n:ℝ)+1)*Real.exp (3*U) := by
      have h200 : (200:ℝ) ≤ Real.exp 200 := by linarith only [Real.add_one_le_exp (200:ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h200 hQExp (by positivity) (Real.exp_nonneg _))
        hLExp (by positivity) (by positivity)) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hU (show 0 ≤ 237+2*(n:ℝ)+3*Q by positivity)
      nlinarith only [h]

end ChaplyginBlowup.Acoustic
