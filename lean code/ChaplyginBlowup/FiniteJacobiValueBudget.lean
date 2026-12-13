import ChaplyginBlowup.FiniteJacobiBesselValueBothOrders

/-! Convert the exact low/high partition bounds for the value source to
the original recurrence budget. The high background multiplies only
the fixed low trace. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 23500000 in
theorem finiteJacobiValue_budget (b a₀ : ℕ) (C K : ℝ) (hC : 0 < C) (hK : 0 < K)
    (θ : ℕ → ℝ) (hθ : ∀ j : ℕ, ((j:ℝ)+2)^3 ≤ θ j) :
    ∃ df dh : ℕ, ∀ {P a : ℝ}, 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, b ≤ n → ∀ (H : ℕ → ℝ), Monotone H → (∀ j, 0 ≤ H j) →
    (3:ℝ)^(b+3)*H (b+2) ≤ P^a₀ →
    let S (k : ℕ) := C*acousticFeedbackDerivativeFactor a P k*((3:ℝ)^(k+1)*H k)
    let W (k : ℕ) := |a| * (2:ℝ)^((k+1)^2)
    let Z (j : ℕ) := P^(j*(n+2))*Real.exp ((j:ℝ)*θ n)
    ∀ {u₀ u₁ f rhs : ℝ}, 0 ≤ u₀ → 0 ≤ u₁ → 0 ≤ f → 0 ≤ rhs →
    u₀ ≤ P^a₀*f → u₁ ≤ Z a₀*rhs → H (n+1)*f ≤ rhs →
    (2:ℝ)^(2*(b+1))*K*(S (b+1)*u₀+(S b+W (b+1))*u₀) ≤ P^df*f ∧
    (2:ℝ)^(2*(n+1))*K*(S (n+1)*u₀+(S b+W (n+1))*u₁) ≤ Z dh*rhs := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (max (8*C) K) (by norm_num : (1:ℝ)<2)
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (Real.exp (θ b)) (by norm_num : (1:ℝ)<2)
  let c := e+12
  let k := a₀+c+1
  refine ⟨(3*k+4)*(b+2+d),3*k+4,?_⟩
  intro P a hP ha n hbn H hHmono hH hLow S W Z u₀ u₁ f rhs hu₀ hu₁ hf hrhs hl hh hHf
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hBase : (3:ℝ)^(b+3) ≥ 1 := one_le_pow₀ (by norm_num)
  have hHlo : H (b+1) ≤ P^a₀ :=
    ((hHmono (Nat.le_succ _)).trans (le_mul_of_one_le_left (hH _) hBase)).trans hLow
  let x (j : ℕ) := P^(j+2)*Real.exp (θ j)
  have hθ₀ (j : ℕ) : 0 ≤ θ j := (by positivity : 0 ≤ ((j:ℝ)+2)^3).trans (hθ j)
  have hPx (j : ℕ) : P ≤ x j :=
    (show P ≤ P^(j+2) by
      simpa only [pow_one] using (pow_le_pow_right₀ hP₁ (show 1 ≤ j+2 by omega))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (hθ₀ j)))
  have hx (j : ℕ) : 1 ≤ x j := hP₁.trans (hPx j)
  have hPow (j l : ℕ) : (x j)^l = P^(l*(j+2))*Real.exp ((l:ℝ)*θ j) := by
    dsimp only [x]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (j+2) l]
  have hSize (j : ℕ) : 0 ≤ S j := by
    have hHj := hH j
    dsimp only [S,acousticFeedbackDerivativeFactor]
    positivity
  have hWeight (j : ℕ) : 0 ≤ W j := by dsimp only [W]; positivity
  have h2 (j : ℕ) : (2:ℝ)^j ≤ P^j := pow_le_pow_left₀ zero_le_two hP _
  have h3 (j : ℕ) : (3:ℝ)^j ≤ P^(2*j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (h2 2)) _
  have hC' : 8*C ≤ P^e := (le_max_left _ _).trans (he.le.trans (h2 e))
  have hK' : K ≤ P^e := (le_max_right _ _).trans (he.le.trans (h2 e))
  have hStat (m j : ℕ) (hjm : j ≤ m+1) : S j ≤ x m^c*H j := by
    have hCF : C*(3*(1+|a|)) ≤ P^e :=
      ((show C*(3*(1+|a|)) ≤ 8*C by
        rw [mul_comm (8:ℝ) C]
        exact mul_le_mul_of_nonneg_left (by linarith only [ha]) hC.le)).trans hC'
    have hF₀ : 0 ≤ acousticFeedbackDerivativeFactor a P j := by
      dsimp only [acousticFeedbackDerivativeFactor]
      positivity
    have hF := (le_mul_of_one_le_left hF₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans
      (acousticFeedbackDerivativeFactor_le hP j)
    have hExp : 11*((j:ℝ)+1)^3 ≤ (c:ℝ)*θ m := by
      have horder : (j:ℝ)+1 ≤ (m:ℝ)+2 := by
        have h' : (j:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hjm
        linarith only [h']
      have hLift : (11:ℝ) ≤ c := by exact_mod_cast (show 11 ≤ c by dsimp only [c]; omega)
      exact mul_le_mul hLift ((pow_le_pow_left₀ (by positivity) horder 3).trans (hθ _)) (by positivity) (by positivity)
    have hN : e+4*(j+1)+2*(j+1) ≤ c*(m+2) := by
      have he' : e ≤ e*(m+2) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left e (show 1 ≤ m+2 by omega)
      have h' := Nat.mul_le_mul_left 6 (show j+1 ≤ m+2 by omega)
      dsimp only [c]
      rw [Nat.add_mul]
      omega
    rw [hPow]
    calc
      _ ≤ (C*(3*(1+|a|)*P^(4*(j+1))*Real.exp (11*((j:ℝ)+1)^3)))*
          (P^(2*(j+1))*H j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF hC.le)
          (mul_le_mul_of_nonneg_right (h3 (j+1)) (hH j))
          (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _) (hH j)) (by positivity)
      _ = (C*(3*(1+|a|)))*(P^(4*(j+1))*P^(2*(j+1)))*Real.exp (11*((j:ℝ)+1)^3)*H j := by ring
      _ ≤ (P^e*(P^(4*(j+1))*P^(2*(j+1))))*Real.exp (11*((j:ℝ)+1)^3)*H j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF (by positivity))
          (by positivity)) (hH _)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hP₁ (by omega : e+(4*(j+1)+2*(j+1)) ≤ c*(m+2)))
          (Real.exp_le_exp.mpr hExp) (Real.exp_pos _).le (by positivity)) (hH _)
  have hLog (m : ℕ) : W (m+1) ≤ x m^c := by
    have htwo : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    have hW' : (2:ℝ)^((m+1+1)^2) ≤ Real.exp (θ m) := by
      refine (pow_le_pow_left₀ zero_le_two htwo _).trans ?_
      rw [← Real.exp_nat_mul,mul_one]
      apply Real.exp_le_exp.mpr
      push_cast
      have h : ((m:ℝ)+2)^2 ≤ ((m:ℝ)+2)^3 := pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) m]) (by decide)
      have h' : ((m:ℝ)+1+1)^2 ≤ ((m:ℝ)+2)^3 := by convert h using 1 <;> ring
      exact h'.trans (hθ m)
    have haP : |a| ≤ P := (ha.trans (by norm_num : (3:ℝ)/2 ≤ 2)).trans hP
    have hP' : P ≤ P^(m+2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ m+2 by omega)
    exact (show W (m+1) ≤ x m from
      mul_le_mul (haP.trans hP') hW' (by positivity) (by positivity)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (hx m) (show 1 ≤ c by dsimp only [c]; omega))
  have hScale (m : ℕ) : (2:ℝ)^(2*(m+1))*K ≤ x m^c := by
    refine (mul_le_mul (h2 _) hK' hK.le (by positivity)).trans ?_
    rw [← pow_add,hPow]
    have hE : 2*(m+1)+e ≤ c*(m+2) := by
      have he' : e ≤ e*(m+2) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left e (show 1 ≤ m+2 by omega)
      dsimp only [c]
      rw [Nat.add_mul]
      omega
    exact (pow_le_pow_right₀ hP₁ hE).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hθ₀ _))))
  have hFixed (m j : ℕ) (hjm : j ≤ m+1) (hjb : j ≤ b+1) : S j ≤ x m^k := by
    have hLoX : H j ≤ x m^a₀ :=
      (hHmono hjb).trans (hHlo.trans (pow_le_pow_left₀ hP₀ (hPx m) a₀))
    calc
      _ ≤ x m^c*H j := hStat m j hjm
      _ ≤ x m^c*x m^a₀ := mul_le_mul_of_nonneg_left hLoX
        (pow_nonneg (zero_le_one.trans (hx m)) c)
      _ = x m^(c+a₀) := (pow_add (x m) c a₀).symm
      _ ≤ _ := pow_le_pow_right₀ (hx m) (by dsimp only [k]; omega)
  have hFixedS : S (b+1) ≤ x b^k := hFixed b (b+1) le_rfl le_rfl
  have hFixedSb (m : ℕ) (hm : b ≤ m) : S b ≤ x m^k :=
    hFixed m b (hm.trans (Nat.le_succ m)) (Nat.le_succ b)
  have hAdd (m : ℕ) {u v d : ℝ} (hd : 0 ≤ d) {j : ℕ}
      (hu : u ≤ x m^j*d) (hv : v ≤ x m^j*d) : u+v ≤ x m^(j+1)*d := calc
    _ ≤ x m^j*d+x m^j*d := add_le_add hu hv
    _ = 2*(x m^j*d) := by ring
    _ ≤ x m*(x m^j*d) := mul_le_mul_of_nonneg_right (hP.trans (hPx _)) (by positivity)
    _ = _ := by rw [pow_succ]; ring
  have hLog' (m : ℕ) : W (m+1) ≤ x m^k :=
    (hLog m).trans (pow_le_pow_right₀ (hx _) (by dsimp only [k]; omega))
  have hSum (m : ℕ) (hm : b ≤ m) : S b+W (m+1) ≤ x m^(k+1) := by
    simpa only [mul_one] using hAdd m (show (0:ℝ) ≤ 1 by norm_num)
      (by simpa only [mul_one] using hFixedSb m hm) (by simpa only [mul_one] using hLog' m)
  have hSmall (m : ℕ) : P^a₀ ≤ x m^k :=
    (pow_le_pow_left₀ hP₀ (hPx _) _).trans (pow_le_pow_right₀ (hx _) (by dsimp only [k]; omega))
  have hUL (m : ℕ) : u₀ ≤ x m^k*f := hl.trans (mul_le_mul_of_nonneg_right (hSmall m) hf)
  have hUH : u₁ ≤ x n^k*rhs := by
    rw [show Z a₀ = x n^a₀ from (hPow _ _).symm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hx _) (by dsimp only [k]; omega)) hrhs)
  have hProduct (m : ℕ) {u v f g : ℝ} {i j : ℕ}
      (huf : u ≤ x m^i*f) (hvg : v ≤ x m^j*g) (hv : 0 ≤ v) (hf' : 0 ≤ f) :
      u*v ≤ x m^(i+j)*(f*g) := by
    rw [pow_add,show x m^i*x m^j*(f*g) = (x m^i*f)*(x m^j*g) by ring]
    exact mul_le_mul huf hvg hv (by positivity)
  have hLeft : S (b+1)*u₀ ≤ x b^(2*k+1)*f := by
    have h := hProduct b (i := k) (j := k) (f := 1) (by simpa only [mul_one] using hFixedS)
      (hUL b) hu₀ zero_le_one
    have hProduct' : S (b+1)*u₀ ≤ x b^(k+k)*f := by simpa only [one_mul] using h
    exact hProduct'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (hx b) (by omega : k+k ≤ 2*k+1)) hf)
  have hRight (m : ℕ) (hm : b ≤ m) {u rhs : ℝ} (hu : 0 ≤ u) (hbudget : u ≤ x m^k*rhs) :
      (S b+W (m+1))*u ≤ x m^(2*k+1)*rhs := by
    have h := hProduct m (i := k+1) (f := 1) (by simpa only [mul_one] using hSum m hm)
      hbudget hu zero_le_one
    simpa only [one_mul,show (k+1)+k = 2*k+1 by omega] using h
  have hMiddle : S (n+1)*u₀ ≤ x n^(2*k+1)*rhs := by
    have hCoeff := (hStat n (n+1) le_rfl).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hx _) (show c ≤ k+1 by dsimp only [k]; omega)) (hH _))
    have h := hProduct n (i := k+1) (j := k) hCoeff (hUL n) hu₀ (hH _)
    rw [show k+1+k = 2*k+1 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_left hHf (by positivity))
  have scale (m : ℕ) {F r : ℝ} (hF : 0 ≤ F) (hr : 0 ≤ r) (hBound : F ≤ x m^(2*k+2)*r) :
      (2:ℝ)^(2*(m+1))*K*F ≤ x m^(3*k+4)*r := by
    have h := hProduct m (i := c) (f := 1) (by simpa only [mul_one] using hScale m)
      hBound hF zero_le_one
    simp only [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (hx _) (by dsimp only [k]; omega)) hr)
  have hxl : x b ≤ P^(b+2+d) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (hd.le.trans (h2 d)) (by positivity)
  have L := scale b (add_nonneg (mul_nonneg (hSize _) hu₀) (mul_nonneg (add_nonneg (hSize _) (hWeight _)) hu₀))
    hf (hAdd b hf hLeft (hRight b le_rfl hu₀ (hUL b)))
  have H := scale n (add_nonneg (mul_nonneg (hSize _) hu₀) (mul_nonneg (add_nonneg (hSize _) (hWeight _)) hu₁))
    hrhs (hAdd n hrhs hMiddle (hRight n hbn hu₁ hUH))
  refine ⟨L.trans ?_,?_⟩
  · rw [Nat.mul_comm (3*k+4) (b+2+d),pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ x b) hxl _) hf
  · exact H.trans_eq (congrArg (fun r => r*rhs) (hPow _ _))

end ChaplyginBlowup.Acoustic
