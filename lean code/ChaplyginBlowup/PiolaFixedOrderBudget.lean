import ChaplyginBlowup.PiolaTameWordBudget
import ChaplyginBlowup.WeakMultiplierTameNorm
import ChaplyginBlowup.WeightedInverseBaseBudget

/-! Fixed-coordinate estimate in the second line of (3.72).
Here `u` represents `η_t`, and `d₀`, `d₁` represent `f₁`, `f₀`,
respectively, in the space-first L² realization. The low-order bound
follows from the same projected equation. -/

noncomputable section

open Finset Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem piolaSlabMultiplierTo_norm_le_of_ae {T B : ℝ} (hB : 0 ≤ B) {n : ℕ}
    {A : List Space → SpaceTime → Space →L[ℝ] Space}
    (hA : ∀ l : List Space, l.length ≤ n → MemLp (A l) ∞ (labelSlabMeasure T))
    {l : List Space} (hl : l.length ≤ n) (h : ∀ᵐ z ∂labelSlabMeasure T, ‖A l z‖ ≤ B) :
    ‖piolaSlabMultiplierTo n hA l‖ ≤ B := by
  rw [piolaSlabMultiplierTo, dif_pos hl]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  obtain ⟨w,rfl⟩ := (spaceFirstSlabEquiv T).surjective v
  simp only [spaceFirstSlabMultiplier_apply, LinearIsometryEquiv.norm_map]
  exact (boundedL2Multiplier (hA l hl)).le_of_opNorm_le
    (boundedL2Multiplier_norm_le (hA l hl) hB h) w

set_option maxHeartbeats 9500000 in
theorem piolaFixedBase_wordMaximum_bound {T κ B F : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ) (hB : 0 ≤ B) (hF : 0 ≤ F) {b n : ℕ} (hbn : b ≤ n)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (u d₀ d₁ : List Space → spaceFirstL2 T)
    (hGbound : ∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖G (I.map axis) z‖ ≤ B)
    (hDbound : ∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖D (I.map axis) z‖ ≤ B)
    (hSource : ∀ k ≤ b, spatialWordMaximum d₀ k+(T/Real.pi)*spatialWordMaximum d₁ k ≤ F)
    (hEq : ∀ l : List Space, l.length ≤ b → κ*‖u l‖ ≤
      ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
      (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖) :
    let R := max 2 ((1+T/Real.pi)*(2:ℝ)^b*B/κ)
    ∀ k ≤ b, spatialWordMaximum u k ≤ R^(1+2*b)*(F/κ) := by
  intro R
  let X (k : ℕ) := (range (k+1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩ (spatialWordMaximum u)
  let s := F/κ
  let C := (1+T/Real.pi)*(2:ℝ)^b*B
  have hR : 2 ≤ R := le_max_left _ _
  have hR₁ : 1 ≤ R := one_le_two.trans hR
  have hCR : C/κ ≤ R := le_max_right _ _
  have hs : 0 ≤ s := div_nonneg hF hκ.le
  have hRatio : 0 ≤ T/Real.pi := div_nonneg hT Real.pi_pos.le
  have hX (k j : ℕ) (hjk : j ≤ k) : spatialWordMaximum u j ≤ X k :=
    le_sup' (spatialWordMaximum u) (mem_range.mpr (Nat.lt_succ_of_le hjk))
  have hX₀ (k : ℕ) : 0 ≤ X k :=
    (spatialWordMaximum_nonneg _ 0).trans (hX k 0 (Nat.zero_le _))
  have hOrder (j : ℕ) (hj : j ≤ b) {V : ℝ} (hV : 0 ≤ V)
      (hLower : ∀ k < j, spatialWordMaximum u k ≤ V) :
      spatialWordMaximum u j ≤ s+(C/κ)*V := by
    apply sup'_le
    intro i _
    let I := List.ofFn i
    let l := I.map axis
    have hI : I.length = j := List.length_ofFn
    have hl : l.length ≤ b := by simpa only [l,List.length_map,hI] using hj
    have hCoeff {A : List Space → SpaceTime → Space →L[ℝ] Space}
        (hA : ∀ l : List Space, l.length ≤ n → MemLp (A l) ∞ (labelSlabMeasure T))
        (hA' : ∀ w : List (Fin 3), w ≠ [] → w.length ≤ b →
          ∀ᵐ z ∂labelSlabMeasure T, ‖A (w.map axis) z‖ ≤ B) :
        ‖spatialWeakCommutator (piolaSlabMultiplierTo n hA) u l‖ ≤ (2:ℝ)^b*B*V := by
      have hNorm (w : List (Fin 3)) (hw₀ : w ≠ []) (hw : w.length ≤ I.length) :
          ‖piolaSlabMultiplierTo n hA (w.map axis)‖ ≤ B := by
        have hwb : w.length ≤ b := hw.trans (by rw [hI]; exact hj)
        exact piolaSlabMultiplierTo_norm_le_of_ae hB hA
          (by simpa only [List.length_map] using hwb.trans hbn) (hA' w hw₀ hwb)
      have h := norm_spatialWeakCommutator_le_of_operatorBound
        (piolaSlabMultiplierTo n hA) u I hB hV hNorm
        (fun k hk => hLower k (hI ▸ hk))
      rw [hI] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB) hV)
    have hSource₀ := norm_weakWord_le_maximum d₀ i
    have hSource₁ := norm_weakWord_le_maximum d₁ i
    have hBound : κ*‖u l‖ ≤ F+C*V := by
      calc
        _ ≤ ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
          (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖ := hEq l hl
        _ ≤ (spatialWordMaximum d₀ j+(2:ℝ)^b*B*V)+
          (T/Real.pi)*(spatialWordMaximum d₁ j+(2:ℝ)^b*B*V) :=
          add_le_add ((norm_sub_le _ _).trans (add_le_add hSource₀ (hCoeff hG hGbound)))
            (mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (add_le_add hSource₁ (hCoeff hD hDbound))) hRatio)
        _ = (spatialWordMaximum d₀ j+(T/Real.pi)*spatialWordMaximum d₁ j)+C*V := by
          dsimp only [C]
          ring
        _ ≤ _ := add_le_add (hSource j hj) le_rfl
    change ‖u l‖ ≤ s+(C/κ)*V
    calc
      _ ≤ (F+C*V)/κ := (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hBound)
      _ = _ := by dsimp only [s]; ring
  have hBase : X 0 ≤ R^1*s := by
    rw [pow_one]
    apply sup'_le
    intro j hj
    have hj₀ : j = 0 := by have := mem_range.mp hj; omega
    subst j
    have h := hOrder 0 (Nat.zero_le _) (V := 0) le_rfl (fun k hk => (Nat.not_lt_zero k hk).elim)
    exact (by simpa only [mul_zero,add_zero] using h : spatialWordMaximum u 0 ≤ s).trans
      (le_mul_of_one_le_left hs hR₁)
  have hStep (k : ℕ) (hk : k < b) : X (k+1) ≤ R^1*(X k+s) := by
    rw [pow_one,mul_add]
    apply sup'_le
    intro j hj
    have hj' : j ≤ k+1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    obtain hj₀ | rfl := hj'.lt_or_eq
    · calc
        _ ≤ X k := hX k j (Nat.lt_succ_iff.mp hj₀)
        _ ≤ R*X k+R*s := (le_mul_of_one_le_left (hX₀ k) hR₁).trans
          (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hR₁) hs))
    · have h := hOrder (k+1) (Nat.succ_le_of_lt hk) (hX₀ k)
        (fun j hj => hX k j (Nat.lt_succ_iff.mp hj))
      rw [add_comm s] at h
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hCR (hX₀ k))
        (le_mul_of_one_le_left hs hR₁))
  have hb := weightedInverse_baseOrderBudget (a := 1) (b := b) hR X (fun _ => s)
    hs (monotone_const) hBase hStep
  intro k hk
  exact (hX b k hk).trans (by simpa only [one_add_one_eq_two] using hb)

set_option maxHeartbeats 15500000 in
theorem exists_piolaFixedOrder_wordMaximum_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) {b m n : ℕ}, 4 ≤ b → b ≤ m → m ≤ n →
    ∀ (G D : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
      (u d₀ d₁ : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo n u),
    ∀ {B₀ B₁ Bsup F₀ F : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ Bsup → 0 ≤ F₀ → 0 ≤ F →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖G (I.map axis) z‖ ≤ Bsup) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖D (I.map axis) z‖ ≤ Bsup) →
    (∀ j ≤ b, spatialWordMaximum d₀ j+(T/Real.pi)*spatialWordMaximum d₁ j ≤ F₀) →
    (∀ j ≤ m, spatialWordMaximum d₀ j+(T/Real.pi)*spatialWordMaximum d₁ j ≤ F) →
    (∀ C ∈ ({G,D} : Set (List Space → SpaceTime → Space →L[ℝ] Space)),
      ∃ C₀ : List Space → SpaceTime → Space →L[ℝ] Space,
        let a (t : ℝ) (j : List Space) (x : Space) := spatialOperatorEntries (C₀ j (t,x))
        ∀ᵐ t ∂timeMeasure T,
          (∀ j ≠ [], ∀ x, C₀ j (t,x) = C j (t,x)) ∧
          (∀ j, ContDiff ℝ ∞ (a t j)) ∧
          (∀ j (e : Space) x, fderiv ℝ (a t j) x e = a t (e::j) x) ∧
          (∀ j : List Space, j.length ≤ m → MemLp (a t j) 2 (volume : Measure Space)) ∧
          (∀ J : List (Fin 3), J.length ≤ b → lpNorm (a t (J.map axis)) 2 volume ≤ B₀) ∧
          ∀ J : List (Fin 3), J.length ≤ m → lpNorm (a t (J.map axis)) 2 volume ≤ B₁) →
    (∀ l : List Space, l.length ≤ m → κ*‖u l‖ ≤
      ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
      (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖) →
    let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^b*Bsup/κ)
    let L := R₀^(1+2*b)*(F₀/κ)
    let C₀ := (1+T/Real.pi)*K*B₀*(6:ℝ)^m
    let C₁ := (1+T/Real.pi)*K*B₁*(2:ℝ)^m*(3:ℝ)^(b+1)
    let R := max 2 (C₀/κ)
    let S := L+(F+C₁*L)/κ
    ∀ j ≤ m, spatialWordMaximum u j ≤ R^(1+2*(m-b))*S := by
  obtain ⟨K,hK,hTame⟩ := exists_tame_piola_wordMaximum_bound
  refine ⟨K,hK,?_⟩
  intro T κ hT hκ b m n hb hbm hmn G D hG hD u d₀ d₁ hu B₀ B₁ Bsup F₀ F
    hB₀ hB₁ hBsup hF₀ hF hGsup hDsup hSource₀ hSources hCoeff hEq R₀ L C₀ C₁ R S
  have hBase : ∀ j ≤ b, spatialWordMaximum u j ≤ L :=
    piolaFixedBase_wordMaximum_bound hT hκ hBsup hF₀ (hbm.trans hmn) hG hD u d₀ d₁
      hGsup hDsup hSource₀ (fun l hl => hEq l (hl.trans hbm))
  have hL : 0 ≤ L := by dsimp only [L,R₀]; positivity
  let P (r : ℕ) := (range (b+r+1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩ (spatialWordMaximum u)
  have hP (r : ℕ) (j : ℕ) (hj : j ≤ b+r) : spatialWordMaximum u j ≤ P r := by
    apply le_sup'
    exact mem_range.mpr (Nat.lt_succ_of_le hj)
  have hP₀ (r : ℕ) : 0 ≤ P r :=
    (spatialWordMaximum_nonneg u 0).trans (hP r 0 (Nat.zero_le _))
  have hR : 2 ≤ R := le_max_left _ _
  have hR₁ : 1 ≤ R := one_le_two.trans hR
  have hRatio : 0 ≤ T/Real.pi := div_nonneg hT Real.pi_pos.le
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hSrc : 0 ≤ (F+C₁*L)/κ := by positivity
  have hS : 0 ≤ S := add_nonneg hL hSrc
  have hStart : P 0 ≤ R^1*S := by
    have h : P 0 ≤ L := by
      apply sup'_le
      intro j hj
      exact hBase j (by simpa only [add_zero,Nat.lt_succ_iff] using mem_range.mp hj)
    have hLS : L ≤ S := le_add_of_nonneg_right hSrc
    exact h.trans (hLS.trans (le_mul_of_one_le_left hS (one_le_pow₀ hR₁)))
  have hStep (r : ℕ) (hr : r < m-b) : P (r+1) ≤ R^1*(P r+S) := by
    rw [pow_one]
    apply sup'_le
    intro j hj
    have hj' : j ≤ b+r+1 := by
      have h := mem_range.mp hj
      omega
    by_cases hsmall : j ≤ b+r
    · exact (hP r j hsmall).trans ((le_add_of_nonneg_right hS).trans
        (le_mul_of_one_le_left (add_nonneg (hP₀ r) hS) hR₁))
    have hjr : j = b+r+1 := by omega
    have hjm : j ≤ m := by omega
    have hHigh : ∀ i ≤ j-1, spatialWordMaximum u i ≤ P r :=
      fun i hi => hP r i (by omega)
    have hTamej := hTame hT hκ hb (show b < j by omega) (hjm.trans hmn)
      G D hG hD u d₀ d₁ hu hB₀ hB₁ hL (hP₀ r) hBase hHigh
      (fun C hC => by
        obtain ⟨C',hC'⟩ := hCoeff C hC
        refine ⟨C',?_⟩
        filter_upwards [hC'] with t ht
        exact ⟨ht.1,ht.2.1,ht.2.2.1,fun l hl => ht.2.2.2.1 l (hl.trans hjm),
          ht.2.2.2.2.1,fun I hI => ht.2.2.2.2.2 I (hI.trans hjm)⟩)
      (fun l hl => hEq l (by simpa only [hl] using hjm))
    have h₆ : (6:ℝ)^j ≤ (6:ℝ)^m := pow_le_pow_right₀ (by norm_num) hjm
    have h₂ : (2:ℝ)^j ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hjm
    have hPow : (2:ℝ)^j*(3:ℝ)^j = (6:ℝ)^j := by
      rw [← mul_pow,show (2:ℝ)*3 = 6 by norm_num]
    have hFirst : K*(2:ℝ)^j*B₀*(3:ℝ)^j*P r ≤ K*B₀*(6:ℝ)^m*P r := by
      calc
        _ = K*B₀*(6:ℝ)^j*P r := by rw [← hPow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₆ (mul_nonneg hK.le hB₀.le)) (hP₀ r)
    have hSecond : K*(2:ℝ)^j*B₁*(3:ℝ)^(b+1)*L ≤ K*(2:ℝ)^m*B₁*(3:ℝ)^(b+1)*L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hK.le) hB₁)
        (by positivity)) hL
    have hRaw : κ*spatialWordMaximum u j ≤ F+C₀*P r+C₁*L := by
      calc
        _ ≤ _ := hTamej
        _ ≤ F+(1+T/Real.pi)*(K*B₀*(6:ℝ)^m*P r+
          K*(2:ℝ)^m*B₁*(3:ℝ)^(b+1)*L) :=
          add_le_add (hSources j hjm) (mul_le_mul_of_nonneg_left
            (add_le_add hFirst hSecond) (add_nonneg zero_le_one hRatio))
        _ = _ := by dsimp only [C₀,C₁]; ring
    calc
      spatialWordMaximum u j ≤ (F+C₀*P r+C₁*L)/κ :=
        (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hRaw)
      _ = (C₀/κ)*P r+(F+C₁*L)/κ := by ring
      _ ≤ R*P r+S := add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (hP₀ r))
        (le_add_of_nonneg_left hL)
      _ ≤ R*(P r+S) := by
        rw [mul_add]
        exact add_le_add le_rfl (le_mul_of_one_le_left hS hR₁)
  have hPall := weightedInverse_baseOrderBudget (b := m-b) (a := 1) hR
    P (fun _ => S) hS (monotone_const) hStart hStep
  intro j hj
  have hRange : j ≤ b+(m-b) := by omega
  exact (hP (m-b) j hRange).trans (by simpa only [one_add_one_eq_two] using hPall)

set_option maxHeartbeats 4700000 in
theorem piolaFixedOrder_coefficient_growth {P A : ℝ} (hP : 2 ≤ P)
    {a b m : ℕ} (ha : 1 ≤ a) (hA : A ≤ P^a) :
    (max 2 (A*(6:ℝ)^m))^(1+2*(m-b)) ≤
      P^(2*a*(m+1))*Real.exp (12*((m:ℝ)+1)^2) := by
  let n := 1+2*(m-b)
  have hn : n ≤ 2*(m+1) := by dsimp only [n]; omega
  have hb₁ : 1 ≤ P := one_le_two.trans hP
  have hb₀ := zero_le_one.trans hb₁
  have hPpow : P ≤ P^a := by
    calc
      P = P^1 := (pow_one P).symm
      _ ≤ P^a := pow_le_pow_right₀ hb₁ ha
  have hR : max 2 (A*(6:ℝ)^m) ≤ P^a*(6:ℝ)^m :=
    max_le (hP.trans (hPpow.trans (le_mul_of_one_le_right (pow_nonneg hb₀ _)
      (one_le_pow₀ (by norm_num))))) (mul_le_mul_of_nonneg_right hA (by positivity))
  have hSix : (6:ℝ) ≤ Real.exp 6 :=
    (by norm_num : (6:ℝ) ≤ 6+1).trans (Real.add_one_le_exp 6)
  have hSixPow : (6:ℝ)^(m*n) ≤ Real.exp (12*((m:ℝ)+1)^2) := by
    have hn' : (n:ℝ) ≤ 2*((m:ℝ)+1) := by exact_mod_cast hn
    have hExponent : ((m*n:ℕ):ℝ)*6 ≤ 12*((m:ℝ)+1)^2 := by
      rw [Nat.cast_mul]
      calc
        _ ≤ (m:ℝ)*(2*((m:ℝ)+1))*6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by positivity)) (by norm_num)
        _ ≤ ((m:ℝ)+1)*(2*((m:ℝ)+1))*6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ (Real.exp 6)^(m*n) := pow_le_pow_left₀ (by norm_num) hSix _
      _ = Real.exp (((m*n:ℕ):ℝ)*6) := (Real.exp_nat_mul 6 (m*n)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hExponent
  calc
    _ ≤ (P^a*(6:ℝ)^m)^n := pow_le_pow_left₀ (by positivity) hR _
    _ = P^(a*n)*(6:ℝ)^(m*n) := by simp only [mul_pow,pow_mul]
    _ ≤ P^(2*a*(m+1))*Real.exp (12*((m:ℝ)+1)^2) :=
      mul_le_mul (pow_le_pow_right₀ hb₁
        (calc
          a*n ≤ a*(2*(m+1)) := Nat.mul_le_mul_left a hn
          _ = 2*a*(m+1) := by ring))
        hSixPow (by positivity) (by positivity)

end ChaplyginBlowup.Acoustic
