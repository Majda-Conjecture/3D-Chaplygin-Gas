import ChaplyginBlowup.WeightedInverseOrderBudget

/-! Collect the coefficient factors in the physical pressure source.
The high coefficient bound appears only next to a fixed-order field. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13000000 in
theorem acousticRawPressure_growth_of_coefficient_bounds
    {C D L L₀ Q B₀ B₁ E T H F₀ F K₀ K : ℝ} (hC : 2 ≤ C)
    {b m : ℕ} (hbm : b ≤ m) (h₂ : (2:ℝ)^m ≤ C) (h₃ : (3:ℝ)^(m+1) ≤ C)
    (hD : D ∈ Set.Icc 0 C) (hL : L ∈ Set.Icc 0 C) (hL₀ : L₀ ∈ Set.Icc 0 C)
    (hQ : Q ∈ Set.Icc 0 C) (hB₀ : B₀ ∈ Set.Icc 0 C) (hE : E ∈ Set.Icc 0 C)
    (hT : Real.sqrt T ≤ C) (hH : 0 ≤ H) (hB₁ : 0 ≤ B₁) (hB₁C : B₁ ≤ C*H)
    (hF₀ : 0 ≤ F₀) (hF : 0 ≤ F) (hK₀ : 0 ≤ K₀) (hK : 0 ≤ K) :
    let V₀ := Real.sqrt T*K₀
    let V := Real.sqrt T*K
    let S₀ := (3:ℝ)^(b+1)*(L*V₀)
    let S := (3:ℝ)^(m+1)*(L*V)
    let D₀ := 2*((2:ℝ)^b*D*S₀)
    let D₁ := 2*((2:ℝ)^m*((D+B₀+E)*S+B₁*S₀))
    (2:ℝ)^b*(Q*(F₀+L₀*V₀+D₀)) ≤ C^11*(F₀+K₀) ∧
    (2:ℝ)^m*(Q*(F+L₀*V+D₁)) ≤ C^11*(F+K+H*K₀) := by
  intro V₀ V S₀ S D₀ D₁
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
  have hV₀ : 0 ≤ V₀ := mul_nonneg (Real.sqrt_nonneg _) hK₀
  have hV : 0 ≤ V := mul_nonneg (Real.sqrt_nonneg _) hK
  have hS₀ : 0 ≤ S₀ := mul_nonneg (by positivity) (mul_nonneg hL.1 hV₀)
  have hS : 0 ≤ S := mul_nonneg (by positivity) (mul_nonneg hL.1 hV)
  have hTwo (n : ℕ) (hn : n ≤ m) : (2:ℝ)^n ≤ C :=
    (pow_le_pow_right₀ (by norm_num) hn).trans h₂
  have hThree (n : ℕ) (hn : n ≤ m) : (3:ℝ)^(n+1) ≤ C :=
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hn)).trans h₃
  have hVBound {x : ℝ} (hx : 0 ≤ x) : Real.sqrt T*x ≤ C*x := mul_le_mul_of_nonneg_right hT hx
  have hSBound {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≤ m) :
      (3:ℝ)^(n+1)*(L*(Real.sqrt T*x)) ≤ C^3*x := calc
    _ ≤ C*(C*(C*x)) := mul_le_mul (hThree n hn)
      (mul_le_mul hL.2 (hVBound hx) (mul_nonneg (Real.sqrt_nonneg _) hx) hC₀)
      (mul_nonneg hL.1 (mul_nonneg (Real.sqrt_nonneg _) hx)) hC₀
    _ = _ := by ring
  have hTerm {x : ℝ} (hx : 0 ≤ x) : L₀*(Real.sqrt T*x) ≤ C^2*x :=
    (mul_le_mul hL₀.2 (hVBound hx) (mul_nonneg (Real.sqrt_nonneg _) hx) hC₀).trans_eq (by ring)
  have hPow {i j : ℕ} (hij : i ≤ j) : C^i ≤ C^j := pow_le_pow_right₀ hC₁ hij
  have hBoth (n : ℕ) (hn : n ≤ m) : 2*(2:ℝ)^n ≤ C^2 :=
    (mul_le_mul hC (hTwo n hn) (by positivity) hC₀).trans_eq (by ring)
  have hDLow : D₀ ≤ C^6*K₀ := calc
    _ = (2*(2:ℝ)^b)*(D*S₀) := by dsimp only [D₀]; ring
    _ ≤ C^2*(C*(C^3*K₀)) := mul_le_mul (hBoth b hbm)
      (mul_le_mul hD.2 (hSBound hK₀ hbm) hS₀ hC₀) (mul_nonneg hD.1 hS₀) (by positivity)
    _ = _ := by ring
  let X := K+H*K₀
  have hX : 0 ≤ X := add_nonneg hK (mul_nonneg hH hK₀)
  have hKX : K ≤ X := le_add_of_nonneg_right (mul_nonneg hH hK₀)
  have hCoef : D+B₀+E ≤ C^3 := calc
    _ ≤ C+C+C := add_le_add (add_le_add hD.2 hB₀.2) hE.2
    _ = 3*C := by ring
    _ ≤ C^2*C := mul_le_mul_of_nonneg_right
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hC 2)) hC₀
    _ = _ := by ring
  have hInside : (D+B₀+E)*S+B₁*S₀ ≤ C^6*X := calc
    _ ≤ C^3*(C^3*K)+(C*H)*(C^3*K₀) := add_le_add
      (mul_le_mul hCoef (hSBound hK le_rfl) hS (by positivity))
      (mul_le_mul hB₁C (hSBound hK₀ hbm) hS₀ (mul_nonneg hC₀ hH))
    _ = C^6*K+C^4*(H*K₀) := by ring
    _ ≤ C^6*K+C^6*(H*K₀) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hPow (by decide)) (mul_nonneg hH hK₀))
    _ = _ := by dsimp only [X]; ring
  have hDHigh : D₁ ≤ C^8*X := calc
    _ = (2*(2:ℝ)^m)*((D+B₀+E)*S+B₁*S₀) := by dsimp only [D₁]; ring
    _ ≤ C^2*(C^6*X) := mul_le_mul (hBoth m le_rfl) hInside
      (add_nonneg (mul_nonneg (add_nonneg (add_nonneg hD.1 hB₀.1) hE.1) hS)
        (mul_nonneg hB₁ hS₀)) (by positivity)
    _ = _ := by ring
  have hFinish (n : ℕ) (hn : n ≤ m) {f k v d : ℝ} (hf : 0 ≤ f) (hk : 0 ≤ k)
      (hv : 0 ≤ v) (hd : 0 ≤ d) (h₁ : v ≤ C^8*k) (h₂ : d ≤ C^8*k) :
      (2:ℝ)^n*(Q*(f+v+d)) ≤ C^11*(f+k) := by
    have hSum : f+v+d ≤ C^9*(f+k) := calc
      _ ≤ f+C^8*k+C^8*k := add_le_add (add_le_add le_rfl h₁) h₂
      _ = f+2*C^8*k := by ring
      _ ≤ C^9*f+C^9*k := add_le_add (le_mul_of_one_le_left hf (one_le_pow₀ hC₁))
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring)) hk)
      _ = _ := by ring
    calc
      _ = ((2:ℝ)^n*Q)*(f+v+d) := by ring
      _ ≤ (C*C)*(C^9*(f+k)) := mul_le_mul
        (mul_le_mul (hTwo n hn) hQ.2 hQ.1 hC₀) hSum (add_nonneg (add_nonneg hf hv) hd)
        (mul_nonneg hC₀ hC₀)
      _ = _ := by ring
  have hD₀ : 0 ≤ D₀ := mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by positivity) hD.1) hS₀)
  have hD₁ : 0 ≤ D₁ := mul_nonneg (by norm_num) (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (add_nonneg (add_nonneg hD.1 hB₀.1) hE.1) hS) (mul_nonneg hB₁ hS₀)))
  refine ⟨hFinish b hbm hF₀ hK₀ (mul_nonneg hL₀.1 hV₀) hD₀ ?_ ?_,?_⟩
  · exact (hTerm hK₀).trans (mul_le_mul_of_nonneg_right (hPow (by decide)) hK₀)
  · exact hDLow.trans (mul_le_mul_of_nonneg_right (hPow (by decide)) hK₀)
  · rw [add_assoc F K (H*K₀)]
    exact hFinish m le_rfl hF hX (mul_nonneg hL₀.1 hV) hD₁
      ((hTerm hK).trans (mul_le_mul (hPow (by decide)) hKX hK (by positivity))) hDHigh

set_option maxHeartbeats 10000000 in
theorem acousticKineticTrace_growth_of_coefficient_bounds
    {C S A N₀ N₁ H L₀ L : ℝ} (hC : 2 ≤ C) {b m : ℕ} (hbm : b ≤ m)
    (h₂ : (2:ℝ)^m ≤ C) (hS : S ∈ Set.Icc 0 C) (hA : A ∈ Set.Icc 0 C)
    (hN₀ : N₀ ∈ Set.Icc 0 C) (hN₁ : 0 ≤ N₁) (hN₁C : N₁ ≤ C*H)
    (hH : 1 ≤ H) (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L) :
    let M := (1+(2:ℝ)^b)*S
    (1+(2:ℝ)^b*M)*L₀ ≤ C^6*L₀ ∧
    L+(2:ℝ)^m*(M*L₀+S*L+(2:ℝ)^m*A*(N₁*L₀+N₀*L)) ≤ C^6*(L+H*L₀) := by
  intro M
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
  have hb := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hbm).trans h₂
  have hPow {i j : ℕ} (hij : i ≤ j) : C^i ≤ C^j := pow_le_pow_right₀ hC₁ hij
  have hM₀ : 0 ≤ M := mul_nonneg (by positivity) hS.1
  have hM : M ≤ C^3 := calc
    _ ≤ (C+C)*C := mul_le_mul (add_le_add hC₁ hb) hS.2 hS.1 (add_nonneg hC₀ hC₀)
    _ = 2*C^2 := by ring
    _ ≤ C*C^2 := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by ring
  let X := L+H*L₀
  have hX : 0 ≤ X := add_nonneg hL (mul_nonneg (zero_le_one.trans hH) hL₀)
  have hLX : L ≤ X := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hH) hL₀)
  have hFirst : M*L₀+S*L ≤ C^3*X := calc
    _ ≤ C^3*(H*L₀)+C^3*L := add_le_add
      (mul_le_mul hM (le_mul_of_one_le_left hL₀ hH) hL₀ (by positivity))
      (mul_le_mul_of_nonneg_right (hS.2.trans (by
        simpa only [pow_one] using hPow (by decide : (1:ℕ) ≤ 3))) hL)
    _ = _ := by dsimp only [X]; ring
  have hSecond : (2:ℝ)^m*A*(N₁*L₀+N₀*L) ≤ C^3*X := calc
    _ ≤ (C*C)*((C*H)*L₀+C*L) := mul_le_mul
      (mul_le_mul h₂ hA.2 hA.1 hC₀)
      (add_le_add (mul_le_mul_of_nonneg_right hN₁C hL₀) (mul_le_mul_of_nonneg_right hN₀.2 hL))
      (add_nonneg (mul_nonneg hN₁ hL₀) (mul_nonneg hN₀.1 hL)) (mul_nonneg hC₀ hC₀)
    _ = _ := by dsimp only [X]; ring
  constructor
  · apply mul_le_mul_of_nonneg_right _ hL₀
    calc
      _ ≤ 1+C*C^3 := add_le_add le_rfl (mul_le_mul hb hM hM₀ hC₀)
      _ = 1+C^4 := by ring
      _ ≤ C^4+C^4 := add_le_add (one_le_pow₀ hC₁) le_rfl
      _ = 2*C^4 := by ring
      _ ≤ C*C^4 := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = C^5 := by ring
      _ ≤ _ := hPow (by decide)
  · have hTail : (2:ℝ)^m*(M*L₀+S*L+(2:ℝ)^m*A*(N₁*L₀+N₀*L)) ≤ C^5*X := calc
      _ ≤ C*(C^3*X+C^3*X) := mul_le_mul h₂ (add_le_add hFirst hSecond)
        (add_nonneg (add_nonneg (mul_nonneg hM₀ hL₀) (mul_nonneg hS.1 hL))
          (mul_nonneg (mul_nonneg (by positivity) hA.1)
            (add_nonneg (mul_nonneg hN₁ hL₀) (mul_nonneg hN₀.1 hL)))) hC₀
      _ = C*(2*C^3)*X := by ring
      _ ≤ C^5*X := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by positivity)) hC₀).trans_eq (by ring)) hX
    calc
      _ ≤ C^5*X+C^5*X := add_le_add (hLX.trans (le_mul_of_one_le_left hX (one_le_pow₀ hC₁))) hTail
      _ = 2*C^5*X := by ring
      _ ≤ (C*C^5)*X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hX
      _ = _ := by ring

end ChaplyginBlowup.Acoustic
