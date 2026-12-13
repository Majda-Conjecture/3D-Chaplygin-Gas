import ChaplyginBlowup.PiolaScaledFlowMatrixBudget

/-! Uniform order bounds for the readout matrix and the mass-scaled
flow matrix, formed from the same positive flow mass. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem one_add_le_pow_next {x y : ℝ} (hx : 2 ≤ x) {n : ℕ} (h : y ≤ x^n) :
    1+y ≤ x^(n+1) := calc
  _ ≤ x^n+x^n := add_le_add (one_le_pow₀ (one_le_two.trans hx)) h
  _ = 2*x^n := by ring
  _ ≤ x*x^n := mul_le_mul_of_nonneg_right hx (pow_nonneg (zero_le_two.trans hx) _)
  _ = _ := (pow_succ' _ _).symm

private theorem scaledMatrixCost_le_pow {x K M s N : ℝ} (hx : 2 ≤ x)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hs : 0 ≤ s) (hN : 0 ≤ N)
    {k u j a : ℕ} (hKp : K ≤ x^k) (hMp : M ≤ x^u) (hSp : s ≤ x^j) (hNp : N ≤ x^a) :
    1+K*(M+s*M*N) ≤ x^(k+(u+j+a+1)+1) := by
  have hx₀ := zero_le_two.trans hx
  have hx₁ := one_le_two.trans hx
  have hTerm : s*M*N ≤ x^(u+j+a) := calc
    _ ≤ x^j*x^u*x^a := mul_le_mul (mul_le_mul hSp hMp hM (by positivity)) hNp hN (by positivity)
    _ = _ := by rw [pow_add x (u+j) a,pow_add x u j]; ring
  have hLeading : M ≤ x^(u+j+a) := hMp.trans (pow_le_pow_right₀ hx₁ (by omega))
  have hSum : M+s*M*N ≤ x^(u+j+a+1) := calc
    _ ≤ x^(u+j+a)+x^(u+j+a) := add_le_add hLeading hTerm
    _ = 2*x^(u+j+a) := by ring
    _ ≤ x*x^(u+j+a) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := (pow_succ' _ _).symm
  have hProd : K*(M+s*M*N) ≤ x^(k+(u+j+a+1)) := by
    rw [pow_add]
    exact mul_le_mul hKp hSum (add_nonneg hM (mul_nonneg (mul_nonneg hs hM) hN)) (by positivity)
  exact one_add_le_pow_next hx hProd

set_option maxHeartbeats 24000000 in
theorem exists_finite_flowMassPower_coordinateBounds (b a : ℕ) (hb : 4 ≤ b) (C₀ : ℝ)
    (θ : ℕ → ℝ := fun j => ((j:ℝ)+1)^4)
    (hθ : ∀ j, b ≤ j → ((j:ℝ)+1)^3 ≤ θ j := by
      intro j _; exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) (by norm_num : 3 ≤ (4:ℕ))) :
    ∃ d : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (X : SpaceTime → Space) (ρ : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    let F (t : I) (x : Space) := velocityJacobian X (t,x)
    let w (t : I) (x : Space) := lagrangianMass X ρ (t,x)
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => X (t,x))) → (∀ t, ContDiff ℝ ∞ (w t)) →
    (∀ t x, w t x ∈ Icc P⁻¹ P) →
    let Raw (t : I) (n : ℕ) (R : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (F t x-1)) n R ∧
      CoordinateL2Bound (fun x => w t x-1) n R
    ∀ {N₀ N₁ H : ℝ}, 0 < N₀ → 0 < N₁ → 0 ≤ H → N₀ ≤ P^a →
    let Z (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*(θ m))
    N₁ ≤ Z a*H → (∀ t : I, Raw t (b+2) N₀) → (∀ t : I, Raw t m N₁) →
    ∀ p : ℝ, |p| ≤ 3 →
    let Q (t : I) (x : Space) := spatialOperatorEntries ((w t x)^p • F t x-1)
    ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ 0 ≤ A₁ ∧ 1+C₀*A₀ ≤ P^d ∧ A₁ ≤ Z d*H ∧
      (∀ t : I, CoordinateL2Bound (Q t) (b+2) A₀) ∧ (∀ t : I, CoordinateL2Bound (Q t) m A₁) := by
  obtain ⟨K,hK,hScale⟩ := exists_flowScaledMatrix_power_wordLp_bound
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max K C₀) (by norm_num : (1:ℝ) < 2)
  let r := b+2
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (Real.exp (8*((r:ℝ)+1)^3)) (by norm_num : (1:ℝ) < 2)
  let e := 6*(r+1)+s
  let lo := k+(e+r+a+1)+1+a
  let hi := k+(8+1+a+1)+1+a
  let d := lo+k+1+hi+a
  refine ⟨d,?_⟩
  intro T P hP m hbm X ρ I F w hX hw hRange Raw N₀ N₁ H hN₀ hN₁ hH hN₀P Z hN₁P hRaw₀ hRaw₁ p hp Q
  let M (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)*(3:ℝ)^j
  let factor (i j : ℕ) (N : ℝ) := 1+K*(M j+(2:ℝ)^j*max (M j) (M i)*N)
  have hM (j : ℕ) : 0 ≤ M j := by dsimp only [M]; positivity
  have hFactor (i j : ℕ) {N : ℝ} (hN : 0 ≤ N) : 0 < factor i j N := by
    have h := (hM j).trans (le_max_left (M j) (M i))
    dsimp only [factor]
    positivity
  have hApply {i j : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
      (hL : ∀ t : I, Raw t i R₀) (hU : ∀ t : I, Raw t j R₁) (t : I) :
      CoordinateL2Bound (Q t) j (factor i j R₀*R₁) := by
    let A (x : Space) := spatialOperatorEntries (F t x-1)
    have hA : ContDiff ℝ ∞ A :=
      spatialOperatorEntries.contDiff.comp (((hX t).fderiv_right (by simp)).sub contDiff_const)
    have hData {n : ℕ} {R : ℝ} (h : Raw t n R) (l : List (Fin 3)) (hl : l.length ≤ n) :=
      And.intro (h.1 l hl).1 (And.intro (h.2 l hl).1 (And.intro (h.1 l hl).2 (h.2 l hl).2))
    exact hScale hP hp (F t) (w t) hA (hw t) (hRange t) hi hij hR₀ hR₁ (hData (hL t)) (hData (hU t))
  let A₀ := factor r r N₀*N₀
  let A₁ := factor b m N₀*N₁
  have hA₀ : 0 < A₀ := mul_pos (hFactor r r hN₀.le) hN₀
  have hA₁ : 0 ≤ A₁ := (mul_pos (hFactor b m hN₀.le) hN₁).le
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hkP : max K C₀ ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hKp : K ≤ P^k := (le_max_left _ _).trans hkP
  have hC₀p : C₀ ≤ P^k := (le_max_right _ _).trans hkP
  have hThree (j : ℕ) : (3:ℝ)^j ≤ P^(2*j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans
      (pow_le_pow_left₀ zero_le_two hP _)) _
  have he : M r ≤ P^e := calc
    _ ≤ (P^(4*(r+1))*P^s)*P^(2*r) := mul_le_mul
      (mul_le_mul_of_nonneg_left (hs.le.trans (pow_le_pow_left₀ zero_le_two hP _)) (by positivity))
      (hThree r) (by positivity) (by positivity)
    _ = P^(4*(r+1)+s+2*r) := by rw [pow_add P (4*(r+1)+s) (2*r),pow_add P (4*(r+1)) s]
    _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega)
  have hA₀p : A₀ ≤ P^lo := by
    have hF : factor r r N₀ ≤ P^(k+(e+r+a+1)+1) := by
      dsimp only [factor]
      rw [max_self]
      exact scaledMatrixCost_le_pow hP hK.le (hM r) (by positivity) hN₀.le hKp he
        (pow_le_pow_left₀ zero_le_two hP r) hN₀P
    exact (mul_le_mul hF hN₀P hN₀.le (by positivity)).trans_eq (pow_add _ _ _).symm
  have hA₀cap : 1+C₀*A₀ ≤ P^d := by
    have h := (mul_le_mul hC₀p hA₀p hA₀.le (by positivity : 0 ≤ P^k)).trans_eq (pow_add _ _ _).symm
    exact (one_add_le_pow_next hP h).trans (pow_le_pow_right₀ hP₁ (by dsimp only [d]; omega))
  have hθm := hθ m hbm
  have hθp : 0 ≤ θ m := (by positivity : 0 ≤ ((m:ℝ)+1)^3).trans hθm
  let z := P^(m+1)*Real.exp (θ m)
  have hZ (j : ℕ) : z^j = Z j := by
    dsimp only [z,Z]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (m+1) j]
  have hPz : P ≤ z := calc
    _ ≤ P^(m+1) := by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ m+1 by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hz₂ := hP.trans hPz
  have hz₁ := one_le_two.trans hz₂
  have hMh (j : ℕ) (hj : j ≤ m) : M j ≤ z^8 := by
    have hj' : (j:ℝ)+1 ≤ (m:ℝ)+1 := add_le_add (Nat.cast_le.mpr hj) le_rfl
    have hExp : ((j:ℝ)+1)^3 ≤ (θ m) :=
      (pow_le_pow_left₀ (by positivity) hj' 3).trans
        (hθ m hbm)
    have hPow : 4*(j+1)+2*j ≤ 8*(m+1) := by omega
    calc
      _ ≤ P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)*P^(2*j) :=
        mul_le_mul_of_nonneg_left (hThree j) (by positivity)
      _ = P^(4*(j+1)+2*j)*Real.exp (8*((j:ℝ)+1)^3) := by rw [pow_add]; ring
      _ ≤ Z 8 := mul_le_mul (pow_le_pow_right₀ hP₁ hPow)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hExp (by norm_num))) (Real.exp_pos _).le (by positivity)
      _ = _ := (hZ 8).symm
  have hTwo : (2:ℝ)^m ≤ z^1 := by
    rw [pow_one]
    exact (pow_le_pow_left₀ zero_le_two hP _).trans ((pow_le_pow_right₀ hP₁ (Nat.le_succ _)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
  have hMmax : max (M m) (M b) ≤ z^8 := max_le (hMh m le_rfl) (hMh b hbm)
  have hA₁p : A₁ ≤ Z d*H := by
    have hFactor' : factor b m N₀ ≤ z^(k+(8+1+a+1)+1) := by
      have h := scaledMatrixCost_le_pow hz₂ hK.le ((hM m).trans (le_max_left _ _)) (by positivity) hN₀.le
        (hKp.trans (pow_le_pow_left₀ hP₀ hPz k)) hMmax hTwo (hN₀P.trans (pow_le_pow_left₀ hP₀ hPz a))
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (le_max_left (M m) (M b)) le_rfl) hK.le)).trans h
    have hN₁z : N₁ ≤ z^a*H := hN₁P.trans_eq (congrArg (fun c : ℝ => c*H) (hZ a).symm)
    rw [← hZ d]
    calc
      _ ≤ z^(k+(8+1+a+1)+1)*(z^a*H) := mul_le_mul hFactor' hN₁z hN₁.le (by positivity)
      _ = z^hi*H := (mul_assoc _ _ _).symm.trans
        (congrArg (fun y : ℝ => y*H) (pow_add z (k+(8+1+a+1)+1) a).symm)
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz₁ (by dsimp only [d]; omega)) hH
  exact ⟨A₀,A₁,hA₀,hA₁,hA₀cap,hA₁p,hApply (i := r) (j := r) (by dsimp only [r]; omega) le_rfl hN₀ hN₀ hRaw₀ hRaw₀,
    hApply hb hbm hN₀ hN₁ (fun t => ⟨fun l hl => (hRaw₀ t).1 l (by omega),
      fun l hl => (hRaw₀ t).2 l (by omega)⟩) hRaw₁⟩

end ChaplyginBlowup.Acoustic
