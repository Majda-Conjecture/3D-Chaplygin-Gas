import ChaplyginBlowup.AcousticPhysicalFeedbackTame
import ChaplyginBlowup.AcousticPredecessorRawSobolev

/-! Absorb the actual feedback coefficients at fixed and high orders
without raising the high background norm to a further power. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12000000 in
theorem exists_pressureFeedback_constants_growth {C₀ C₁ Ccomm : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hCcomm : 0 ≤ Ccomm) (b a₀ : ℕ)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ p : ℕ, 2 ≤ p ∧
    ∀ {a R P T B N₀ N₁ N₂ s d : ℝ} {m : ℕ},
    2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 → b ≤ m → 1 ≤ B →
    0 ≤ N₀ → N₀ ≤ P^a₀ → 0 ≤ N₁ → N₁ ≤ (3:ℝ)^(m+1)*B → 0 ≤ N₂ → N₂ ≤ P^a₀ →
    Real.sqrt T ≤ P^a₀ →
    let M := max ‖staticScalarFeedbackMap‖ ‖staticPressureFeedbackMap‖
    let L := ‖acousticVectorInsert‖+1
    let Q := ‖acousticVectorL2‖
    let W (j : ℕ) := |a| * (max 1 (R⁻¹))^(j+1)*(2:ℝ)^((j+1)^2)
    let J (j : ℕ) := (max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j
    let D := M*W b+C₁*J (b+2)*N₂
    let L₀ := s*‖acousticVectorInsert‖+d
    let F₀ := Ccomm*(C₀*J b*N₀)
    let F₁ := Ccomm*(C₀*J m*N₁)
    let E := M*W m
    let X := P^(p*(m+1))*Real.exp ((p:ℝ)*((m:ℝ)+1)^orderPower)
    s ∈ Icc 0 D → d ∈ Icc 0 D →
    D ∈ Icc 0 X ∧ L ∈ Icc 0 X ∧ L₀ ∈ Icc 0 X ∧ Q ∈ Icc 0 X ∧ F₀ ∈ Icc 0 X ∧ E ∈ Icc 0 X ∧
    Real.sqrt T ≤ X ∧ 0 ≤ F₁ ∧ F₁ ≤ X*B := by
  let M := max ‖staticScalarFeedbackMap‖ ‖staticPressureFeedbackMap‖
  let L := ‖acousticVectorInsert‖+1
  let Q := ‖acousticVectorL2‖
  have hM : 0 ≤ M := (norm_nonneg staticScalarFeedbackMap).trans (le_max_left _ _)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hQ : 0 ≤ Q := norm_nonneg acousticVectorL2
  let e := Real.exp (11*((b:ℝ)+3)^3)
  let S := (3:ℝ)/2*M+C₁+Ccomm*C₀+L+Q+e
  have he : 0 < e := Real.exp_pos _
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt S (by norm_num : (1:ℝ)<2)
  let r := 2*k+(k+9)*(b+3)+a₀+2
  let p := r+k+11
  have hp : 2 ≤ p := by dsimp only [p,r]; omega
  refine ⟨p,hp,?_⟩
  intro a R P T B N₀ N₁ N₂ s d m hP hR ha hbm hB hN₀ hN₀P hN₁ hN₁B hN₂ hN₂P hTP
    M₀ L' Q' W J D L₀ F₀ F₁ E X hs hd
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hSP : S ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hCP : 0 ≤ Ccomm*C₀ := mul_nonneg hCcomm hC₀.le
  have hM' : M₀*|a| ≤ P^k := calc
    _ ≤ M*((3:ℝ)/2) := mul_le_mul_of_nonneg_left ha hM
    _ ≤ S := by
      dsimp only [S]
      linarith only [hC₁,hCP,hL,hQ,he]
    _ ≤ _ := hSP
  have hC₀P : Ccomm*C₀ ≤ P^k := calc
    _ ≤ S := by
      dsimp only [S]
      linarith only [hM,hC₁,hL,hQ,he]
    _ ≤ _ := hSP
  have hC₁P : C₁ ≤ P^k := calc
    _ ≤ S := by
      dsimp only [S]
      linarith only [hM,hCP,hL,hQ,he]
    _ ≤ _ := hSP
  have hLP : L ≤ P^k := calc
    _ ≤ S := by
      dsimp only [S]
      linarith only [hM,hC₁,hCP,hQ,he]
    _ ≤ _ := hSP
  have hQP : Q ≤ P^k := calc
    _ ≤ S := by
      dsimp only [S]
      linarith only [hM,hC₁,hCP,hL,he]
    _ ≤ _ := hSP
  have heP : e ≤ P^k := calc
    _ ≤ S := by
      dsimp only [S]
      linarith only [hM,hC₁,hCP,hL,hQ]
    _ ≤ _ := hSP
  have hRi : max 1 (R⁻¹) = 1 := max_eq_left (by
    simpa only [inv_one] using (inv_le_inv₀ (zero_lt_one.trans_le hR) zero_lt_one).mpr hR)
  have hStatic (j : ℕ) : M₀*W j ≤ P^k*Real.exp (((j:ℝ)+1)^2) := by
    rw [show W j = |a| * (2:ℝ)^((j+1)^2) by simp [W,hRi],← mul_assoc]
    apply mul_le_mul hM' _ (by positivity) (by positivity)
    have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      _ ≤ (Real.exp 1)^((j+1)^2) := pow_le_pow_left₀ zero_le_two ht _
      _ = _ := by rw [← Real.exp_nat_mul] <;> push_cast <;> ring_nf
  have hExpBase (j : ℕ) : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hExpLow (j : ℕ) (hj : j ≤ b+2) : Real.exp (11*((j:ℝ)+1)^3) ≤ e := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity) _ 3
    exact_mod_cast show j+1 ≤ b+3 by omega
  have hStaticLow : M₀*W b ≤ P^(2*k) := calc
    _ ≤ P^k*Real.exp (((b:ℝ)+1)^2) := hStatic b
    _ ≤ P^k*P^k := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ heP) (by positivity)
      apply Real.exp_le_exp.mpr
      have h₁ := pow_le_pow_right₀ (hExpBase b) (show (2:ℕ) ≤ 3 by decide)
      have h₂ := pow_le_pow_left₀ (show 0 ≤ (b:ℝ)+1 by positivity) (show (b:ℝ)+1 ≤ (b:ℝ)+3 by linarith) 3
      have h₃ : 0 ≤ ((b:ℝ)+3)^3 := by positivity
      linarith only [h₁,h₂,h₃]
    _ = _ := by rw [two_mul,pow_add]
  have hLow {C N : ℝ} (hCP : C ≤ P^k) (hN : 0 ≤ N) (hNP : N ≤ P^a₀)
      (j : ℕ) (hj : j ≤ b+2) : C*J j*N ≤ P^(r-2) := by
    have hExpn : (k+9)*(j+1) ≤ (k+9)*(b+3) := Nat.mul_le_mul_left _ (by omega)
    have hNN : N ≤ (3:ℝ)^(j+1)*N := le_mul_of_one_le_left hN (one_le_pow₀ (by norm_num))
    have h := physicalAcousticFeedback_highCoefficient_growth hP hR ha hCP hN hN hNN
    calc
      _ ≤ P^((k+9)*(j+1))*Real.exp (11*((j:ℝ)+1)^3)*N := h
      _ ≤ P^((k+9)*(b+3))*P^k*P^a₀ := mul_le_mul
        (mul_le_mul (pow_le_pow_right₀ hP₁ hExpn) ((hExpLow j hj).trans heP)
          (Real.exp_pos _).le (pow_nonneg hP₀ _)) hNP hN (by positivity)
      _ = P^((k+9)*(b+3)+k+a₀) := by rw [pow_add,pow_add]
      _ ≤ P^(r-2) := pow_le_pow_right₀ hP₁ (by dsimp only [r]; omega)
  have hD' : D ≤ P^(r-1) := calc
    _ ≤ P^(r-2)+P^(r-2) := add_le_add
      (hStaticLow.trans (pow_le_pow_right₀ hP₁ (by dsimp only [r]; omega)))
      (hLow hC₁P hN₂ hN₂P (b+2) le_rfl)
    _ = (2:ℝ)*P^(r-2) := (two_mul _).symm
    _ ≤ P*P^(r-2) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [← pow_succ'] <;> congr 1 <;> dsimp only [r] <;> omega
  have hF₀ : F₀ ≤ P^(r-2) := by
    have h := hLow hC₀P hN₀ hN₀P b (by omega)
    convert h using 1 <;> dsimp only [F₀] <;> ring
  have hL₀ : L₀ ≤ P^(r+k) := calc
    _ ≤ D*L := by
      dsimp only [L₀,L]
      rw [mul_add,mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg acousticVectorInsert)) hd.2
    _ ≤ P^r*P^k := mul_le_mul (hD'.trans (pow_le_pow_right₀ hP₁ (Nat.sub_le _ _))) hLP hL (by positivity)
    _ = _ := (pow_add P r k).symm
  have hpOrder : p ≤ p*(m+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.zero_le m))
  have hXP : P^p ≤ X := (pow_le_pow_right₀ hP₁ hpOrder).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hToX {i : ℕ} (hi : i ≤ p) : P^i ≤ X := (pow_le_pow_right₀ hP₁ hi).trans hXP
  have hE' : E ≤ X := (hStatic m).trans (mul_le_mul
    (pow_le_pow_right₀ hP₁ ((show k ≤ p by dsimp only [p]; omega).trans hpOrder))
    (Real.exp_le_exp.mpr (by
      have h₁ := pow_le_pow_right₀ (hExpBase m) (show 2 ≤ orderPower by omega)
      exact h₁.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ p by omega)))))
    (Real.exp_pos _).le (by positivity))
  have hF₁ : F₁ ≤ X*B := by
    have h := physicalAcousticFeedback_highCoefficient_growth hP hR ha hC₀P hN₁
      (zero_le_one.trans hB) hN₁B
    calc
      F₁ = (Ccomm*C₀)*J m*N₁ := by dsimp only [F₁]; ring
      _ ≤ _ := h
      _ ≤ X*B := mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ (by dsimp only [p]; omega)))
          (Real.exp_le_exp.mpr (by
            apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hExpBase m) hOrderPower)
              (by norm_num : (0:ℝ) ≤ 11)).trans
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 11 ≤ p by dsimp only [p]; omega))
              (by positivity))) (Real.exp_pos _).le (by positivity)) (zero_le_one.trans hB)
  have hJ (j : ℕ) : 0 ≤ J j := by dsimp only [J,acousticFeedbackDerivativeFactor]; positivity
  have hW (j : ℕ) : 0 ≤ W j := by dsimp only [W]; positivity
  exact ⟨⟨add_nonneg (mul_nonneg hM (hW b)) (mul_nonneg (mul_nonneg hC₁.le (hJ (b+2))) hN₂),
       hD'.trans (hToX (by dsimp only [p]; omega))⟩,
    ⟨hL,hLP.trans (hToX (by dsimp only [p]; omega))⟩,
    ⟨add_nonneg (mul_nonneg hs.1 (norm_nonneg acousticVectorInsert)) hd.1,
      hL₀.trans (hToX (by dsimp only [p]; omega))⟩,
    ⟨hQ,hQP.trans (hToX (by dsimp only [p]; omega))⟩,
    ⟨mul_nonneg hCcomm (mul_nonneg (mul_nonneg hC₀.le (hJ b)) hN₀),
      hF₀.trans (hToX (by dsimp only [p]; omega))⟩,
    ⟨mul_nonneg hM (hW m),hE'⟩,
    hTP.trans (hToX (by dsimp only [p,r]; omega)),
    mul_nonneg hCcomm (mul_nonneg (mul_nonneg hC₀.le (hJ m)) hN₁),hF₁⟩

end ChaplyginBlowup.Acoustic
