import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! The fixed-coordinate Sobolev estimate keeps the high matrix bound
out of the recursive coefficient. Inserting the geometric constants
therefore preserves the fourth-power exponent in (3.74). -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem labelTimeSobolevNorm_monotone {T : ℝ} (U : List Space → spaceFirstL2 T) :
    Monotone (labelTimeSobolevNorm U) := by
  intro b m hbm
  unfold labelTimeSobolevNorm
  apply Real.sqrt_le_sqrt
  let d (k : ℕ) := ∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis)‖^2
  have hd (k : ℕ) : 0 ≤ d k := sum_nonneg (fun _ _ => sq_nonneg _)
  change (∑ k ∈ range (b+1), (b.choose k:ℝ)*d k) ≤
    ∑ k ∈ range (m+1), (m.choose k:ℝ)*d k
  calc
    _ ≤ ∑ k ∈ range (b+1), (m.choose k:ℝ)*d k := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hbm) (hd k)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hbm))
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (hd k))

set_option maxHeartbeats 16000000 in
theorem piolaFixedOrder_Sobolev_coefficientGrowth
    {T κ K P B₀ B₁ Bsup F₀ F H : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hP : 2 ≤ P)
    (hK : 0 ≤ K) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hBsup : 0 ≤ Bsup)
    (hF₀ : 0 ≤ F₀) (hF : F₀ ≤ F) (hH : 0 ≤ H)
    {a b m : ℕ} (ha : 1 ≤ a)
    (ht : 1+T/Real.pi ≤ P^a) (hκP : κ⁻¹ ≤ P^a) (hKP : K ≤ P^a)
    (hB₀P : B₀ ≤ P^a) (hBsupP : Bsup ≤ P^a)
    (hB₁P : B₁ ≤ P^(a*(m+1))*Real.exp ((a:ℝ)*((m:ℝ)+1)^4)*H) :
    let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^b*Bsup/κ)
    let L := R₀^(1+2*b)*(F₀/κ)
    let C₀ := (1+T/Real.pi)*K*B₀*(6:ℝ)^m
    let C₁ := (1+T/Real.pi)*K*B₁*(2:ℝ)^m*(3:ℝ)^(b+1)
    let R := max 2 (C₀/κ)
    let d := (3*a+b)*(1+2*b)+a
    let C := 12*a+d+2*(b+1)+13
    (2:ℝ)^m*(R^(1+2*(m-b))*(L+(F+C₁*L)/κ)) ≤
      P^(C*(m+1))*Real.exp ((C:ℝ)*((m:ℝ)+1)^4)*(F+H*F₀) := by
  intro R₀ L C₀ C₁ R d C
  let q := 1+T/Real.pi
  let x := (m:ℝ)+1
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hF' := hF₀.trans hF
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hx₀ := zero_le_one.trans hx
  have h2 (j : ℕ) : (2:ℝ)^j ≤ P^j := pow_le_pow_left₀ zero_le_two hP _
  have h3 (j : ℕ) : (3:ℝ)^j ≤ P^(2*j) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    exact (by norm_num : (3:ℝ) ≤ 2^2).trans (h2 2)
  have hR₀ : R₀ ≤ P^(3*a+b) := by
    change max 2 (q*(2:ℝ)^b*Bsup/κ) ≤ P^(3*a+b)
    apply max_le
    · exact hP.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ 3*a+b by omega))
    · calc
        _ = q*(2:ℝ)^b*Bsup*κ⁻¹ := div_eq_mul_inv _ _
        _ ≤ P^a*P^b*P^a*P^a :=
          mul_le_mul (mul_le_mul (mul_le_mul ht (h2 b) (by positivity) (by positivity))
            hBsupP hBsup (by positivity)) hκP (inv_nonneg.mpr hκ.le) (by positivity)
        _ = _ := by rw [← pow_add,← pow_add,← pow_add]; congr 1; omega
  have hL : L ≤ P^d*F₀ := by
    calc
      _ ≤ (P^(3*a+b))^(1+2*b)*(F₀*P^a) := mul_le_mul
        (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)) hR₀ _)
        (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hκP hF₀)
        (div_nonneg hF₀ hκ.le) (by positivity)
      _ = _ := by dsimp only [d]; rw [← pow_mul]; rw [pow_add]; ring
  have hA : q*K*B₀*κ⁻¹ ≤ P^(4*a) := by
    calc
      _ ≤ P^a*P^a*P^a*P^a := mul_le_mul (mul_le_mul (mul_le_mul ht hKP hK
        (by positivity)) hB₀P hB₀ (by positivity)) hκP (inv_nonneg.mpr hκ.le) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,← pow_add]; congr 1; omega
  have hR : R^(1+2*(m-b)) ≤ P^(8*a*(m+1))*Real.exp (12*x^2) := by
    have h := piolaFixedOrder_coefficient_growth (b := b) (m := m) hP
      (show 1 ≤ 4*a by omega) hA
    have he : C₀/κ = (q*K*B₀*κ⁻¹)*(6:ℝ)^m := by dsimp only [C₀,q]; ring
    simpa only [R,he,show 2*(4*a)*(m+1) = 8*a*(m+1) by ring,x] using h
  let e := 3*a+m+2*(b+1)
  have hC₁ : C₁/κ ≤ P^e*B₁ := by
    calc
      _ = q*K*κ⁻¹*(2:ℝ)^m*3^(b+1)*B₁ := by dsimp only [C₁,q]; ring
      _ ≤ (P^a*P^a*P^a*P^m*P^(2*(b+1)))*B₁ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul ht hKP hK (by positivity))
          hκP (inv_nonneg.mpr hκ.le) (by positivity)) (h2 m) (by positivity) (by positivity))
          (h3 (b+1)) (by positivity) (by positivity)) hB₁
      _ = P^(a+a+a+m+2*(b+1))*B₁ := by simp only [pow_add]
      _ = _ := congrArg (fun k : ℕ => P^k*B₁) (by dsimp only [e]; omega)
  let A := 4*a+d+2*(b+1)+2
  let W := P^(A*(m+1))*Real.exp ((a:ℝ)*x^4)
  have hWA : 0 ≤ W := by dsimp only [W]; positivity
  have hSmall (s : ℕ) (hs : s ≤ A*(m+1)) : P^s ≤ W :=
    (pow_le_pow_right₀ hP₁ hs).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hAL : d+a+1 ≤ A := by dsimp only [A]; omega
  have hAM : A ≤ A*(m+1) := by rw [Nat.mul_succ]; exact Nat.le_add_left _ _
  have hLower : L+F/κ ≤ W*F := by
    calc
      _ ≤ P^d*F+P^a*F := add_le_add (hL.trans (mul_le_mul_of_nonneg_left hF (by positivity)))
        (by simpa only [div_eq_mul_inv,mul_comm F] using mul_le_mul_of_nonneg_left hκP hF')
      _ ≤ P^(d+a+1)*F := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ hF'
        calc
          _ ≤ P^(d+a)+P^(d+a) := add_le_add (pow_le_pow_right₀ hP₁ (by omega))
            (pow_le_pow_right₀ hP₁ (by omega))
          _ = P^(d+a)*2 := by ring
          _ ≤ P^(d+a)*P := mul_le_mul_of_nonneg_left hP (by positivity)
          _ = _ := (pow_succ P (d+a)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hSmall _ (hAL.trans hAM)) hF'
  have hL₀ : 0 ≤ L := by dsimp only [L,R₀]; positivity
  have hHigh : C₁/κ*L ≤ W*(H*F₀) := by
    have he : e+a*(m+1)+d ≤ A*(m+1) := by
      let k := 3*a+2*(b+1)+d
      have hk : k ≤ k*(m+1) := by rw [Nat.mul_succ]; exact Nat.le_add_left _ _
      calc
        _ = k+m+a*(m+1) := by dsimp only [e,k]; ring
        _ ≤ k*(m+1)+(m+1)+a*(m+1) :=
          Nat.add_le_add (Nat.add_le_add hk (Nat.le_succ m)) le_rfl
        _ = (k+1+a)*(m+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [k,A]; omega)
    calc
      _ ≤ (P^e*B₁)*(P^d*F₀) :=
        mul_le_mul hC₁ hL hL₀ (by positivity)
      _ ≤ (P^e*(P^(a*(m+1))*Real.exp ((a:ℝ)*x^4)*H))*(P^d*F₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB₁P (by positivity)) (by positivity)
      _ = (P^(e+a*(m+1)+d)*Real.exp ((a:ℝ)*x^4))*(H*F₀) := by
        rw [pow_add P (e+a*(m+1)) d,pow_add P e (a*(m+1))]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ he) (by positivity)) (by positivity)
  have hS : L+(F+C₁*L)/κ ≤ W*(F+H*F₀) := by
    rw [show L+(F+C₁*L)/κ = (L+F/κ)+(C₁/κ)*L by ring,mul_add]
    exact add_le_add hLower hHigh
  have hNonneg : 0 ≤ L+(F+C₁*L)/κ := by dsimp only [C₁]; positivity
  have hXpow : x^2 ≤ x^4 := by
    have h₁ : 1 ≤ x^2 := one_le_pow₀ hx
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg x)]
  have hCexp : 12*x^2+(a:ℝ)*x^4 ≤ (C:ℝ)*x^4 := by
    have hc : (a:ℝ)+12 ≤ (C:ℝ) := by exact_mod_cast (show a+12 ≤ C by dsimp only [C]; omega)
    exact (by nlinarith only [hXpow] : 12*x^2+(a:ℝ)*x^4 ≤ ((a:ℝ)+12)*x^4).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  have hCp : m+8*a*(m+1)+A*(m+1) ≤ C*(m+1) := by
    calc
      _ ≤ (m+1)+8*a*(m+1)+A*(m+1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.le_succ m) le_rfl) le_rfl
      _ = (1+8*a+A)*(m+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [C,A]; omega)
  calc
    _ ≤ P^m*((P^(8*a*(m+1))*Real.exp (12*x^2))*(W*(F+H*F₀))) :=
      mul_le_mul (h2 m) (mul_le_mul hR hS hNonneg (by positivity)) (by positivity) (by positivity)
    _ = (P^(m+8*a*(m+1)+A*(m+1))*Real.exp (12*x^2+(a:ℝ)*x^4))*(F+H*F₀) := by
      dsimp only [W]
      rw [pow_add P (m+8*a*(m+1)) (A*(m+1)),pow_add P m (8*a*(m+1)),Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ hP₁ hCp) (Real.exp_le_exp.mpr hCexp) (by positivity) (by positivity))
      (by positivity)

end ChaplyginBlowup.Acoustic
