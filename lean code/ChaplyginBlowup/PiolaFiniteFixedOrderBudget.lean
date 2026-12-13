import ChaplyginBlowup.PiolaFixedOrderBudget
import ChaplyginBlowup.PiolaFiniteCommutatorTame

/-! The fixed low-order solve and the higher commutator estimate act on
one solution. The high background multiplies only its fixed-order bound. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem spatialProductCommutator_eq_bounded {T : ℝ} {b : ℕ}
    {A : List Space → SpaceTime → Space →L[ℝ] Space}
    (hA : ∀ w : List Space, w.length ≤ b → MemLp (A w) ∞ (labelSlabMeasure T))
    (u : List Space → spaceFirstL2 T) (l : List Space) (hl : l.length ≤ b) :
    spatialProductCommutator (fun w => piolaSlabProduct (A w)) u l =
      spatialWeakCommutator (piolaSlabMultiplierTo b hA) u l := by
  unfold spatialProductCommutator spatialWeakCommutator
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hpD := derivativePartitions_length (List.mem_filter.mp hp).1
  have hpLen : p.1.length ≤ b := by omega
  change piolaSlabProduct (A p.1) (u p.2) = piolaSlabMultiplierTo b hA p.1 (u p.2)
  rw [piolaSlabProduct_eq_of_memLp (slabProductMemLp_of_bounded (hA p.1 hpLen) _),
    slabProduct_eq_bounded (hA p.1 hpLen),piolaSlabMultiplierTo,dif_pos hpLen]

set_option maxHeartbeats 15500000 in
theorem exists_piolaFiniteFixedOrder_wordMaximum_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) {b m n : ℕ}, 4 ≤ b → b ≤ m → m ≤ n →
    ∀ (G D : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : FinitePiolaSpatialCoefficients T n G)
      (hD : FinitePiolaSpatialCoefficients T n D)
      (hGbase : ∀ l : List Space, l.length ≤ b → MemLp (G l) ∞ (labelSlabMeasure T))
      (hDbase : ∀ l : List Space, l.length ≤ b → MemLp (D l) ∞ (labelSlabMeasure T))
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
      ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G j)) u l‖+
      (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D j)) u l‖) →
    let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^b*Bsup/κ)
    let L := R₀^(1+2*b)*(F₀/κ)
    let C₀ := (1+T/Real.pi)*K*B₀*(6:ℝ)^m
    let C₁ := (1+T/Real.pi)*K*B₁*(2:ℝ)^m*(3:ℝ)^(b+1)
    let R := max 2 (C₀/κ)
    let S := L+(F+C₁*L)/κ
    ∀ j ≤ m, spatialWordMaximum u j ≤ R^(1+2*(m-b))*S := by
  obtain ⟨K,hK,hTame⟩ := exists_tame_finitePiolaCommutator_norm_of_predecessor
  refine ⟨K,hK,?_⟩
  intro T κ hT hκ b m n hb hbm hmn G D hG hD hGbase hDbase u d₀ d₁ hu B₀ B₁ Bsup F₀ F
    hB₀ hB₁ hBsup hF₀ hF hGsup hDsup hSource₀ hSources hCoeff hEq R₀ L C₀ C₁ R S
  have hBase : ∀ j ≤ b, spatialWordMaximum u j ≤ L := by
    apply piolaFixedBase_wordMaximum_bound hT hκ hBsup hF₀ (le_rfl (a := b)) hGbase hDbase
      u d₀ d₁ hGsup hDsup hSource₀
    intro l hl
    rw [← spatialProductCommutator_eq_bounded hGbase u l hl,
      ← spatialProductCommutator_eq_bounded hDbase u l hl]
    exact hEq l (hl.trans hbm)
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
    have hComm (A : List Space → SpaceTime → Space →L[ℝ] Space)
        (hA : FinitePiolaSpatialCoefficients T n A) (ha : A ∈ ({G,D} : Set
          (List Space → SpaceTime → Space →L[ℝ] Space))) (i : Fin j → Fin 3) :
        ‖spatialProductCommutator (fun w => piolaSlabProduct (A w)) u ((List.ofFn i).map axis)‖ ≤
          K*(2:ℝ)^j*(B₁*((3:ℝ)^(b+1)*L)+B₀*((3:ℝ)^j*P r)) := by
      let I := List.ofFn i
      have hLen : I.length = j := List.length_ofFn
      have coeff := hCoeff A ha
      obtain ⟨A₀,hA₀⟩ := coeff
      have hPrev : HasSpatialWeakDerivativesTo (j-1) u := fun l e hl =>
        hu l e (hl.trans_le (Nat.sub_le j 1 |>.trans (hjm.trans hmn)))
      have hh := hTame n I b (hLen.symm ▸ hjm.trans hmn) hb (hLen.symm ▸ (show b < j by omega))
        A A₀ hA u (hLen.symm ▸ hPrev) hB₀ hB₁ (by
          filter_upwards [hA₀] with t ht
          exact ⟨ht.1,ht.2.1,ht.2.2.1,fun l hl => ht.2.2.2.1 l (hl.trans (hLen.symm ▸ hjm)),
            ht.2.2.2.2.1,fun l hl => ht.2.2.2.2.2 l (hl.trans (hLen.symm ▸ hjm))⟩)
      have hLow := norm_spatialWordTimeControl_le_of_wordMaximum u b hL hBase
      have hHigher := norm_spatialWordTimeControl_le_of_wordMaximum u (j-1) (hP₀ r) hHigh
      have hAdd : j-1+1 = j := by omega
      simp only [hAdd] at hHigher
      simp only [hLen] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hLow hB₁) (mul_le_mul_of_nonneg_left hHigher hB₀.le)) (by positivity))
    have hTamej : κ*spatialWordMaximum u j ≤
        spatialWordMaximum d₀ j+(T/Real.pi)*spatialWordMaximum d₁ j+
          (1+T/Real.pi)*(K*(2:ℝ)^j*B₀*(3:ℝ)^j*P r+K*(2:ℝ)^j*B₁*(3:ℝ)^(b+1)*L) := by
      unfold spatialWordMaximum
      rw [Finset.mul₀_sup' hκ.le]
      apply sup'_le
      intro i _
      let I := List.ofFn i
      let l := I.map axis
      have hl : l.length ≤ m := by simpa only [l,I,List.length_map,List.length_ofFn] using hjm
      have hG' := hComm G hG (by simp) i
      have hD' := hComm D hD (by simp) i
      refine (hEq l hl).trans ?_
      calc
        _ ≤ spatialWordMaximum d₀ j+K*(2:ℝ)^j*(B₁*((3:ℝ)^(b+1)*L)+B₀*((3:ℝ)^j*P r))+
            (T/Real.pi)*(spatialWordMaximum d₁ j+K*(2:ℝ)^j*(B₁*((3:ℝ)^(b+1)*L)+B₀*((3:ℝ)^j*P r))) :=
          add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_weakWord_le_maximum d₀ i) hG'))
            (mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (add_le_add (norm_weakWord_le_maximum d₁ i) hD')) hRatio)
        _ = _ := by
          change _ = spatialWordMaximum d₀ j+(T/Real.pi)*spatialWordMaximum d₁ j+
            (1+T/Real.pi)*(K*(2:ℝ)^j*B₀*(3:ℝ)^j*P r+K*(2:ℝ)^j*B₁*(3:ℝ)^(b+1)*L)
          ring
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

end ChaplyginBlowup.Acoustic
