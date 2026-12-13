import ChaplyginBlowup.SeedGevreySpatialShift
import ChaplyginBlowup.InitialPacket

/-! Combine the separated angular and spatial constants for the second velocity
into the single profile-order bound of the seed estimate. -/
noncomputable section
namespace ChaplyginBlowup.Seed

theorem exists_secondVelocity_joint_budget {C E B τ : ℝ} (hC : 0 ≤ C)
    (hE : 1 ≤ E) (hB : 1 ≤ B) (hτ : 0 ≤ τ) (p : ℕ) :
    ∃ k : ℕ, ∀ X ≥ 2, ∀ i j : ℕ,
      let c := C*(X^1000)^p
      let α := E*(angularWidth X)⁻¹
      let w := E^2*(1+4*α)*(5*α)^j*(j.factorial:ℝ)^2
      let b := B^(j+1)*(j.factorial:ℝ)^2*((angularWidth X)⁻¹)^j
      c*(b+1+τ*w)*c^i*(i.factorial:ℝ)^2 ≤
        X^(k*(i+j+1))*((i+j).factorial:ℝ)^2 := by
  let L := 3+C+B+E^2*(1+4*E)+5*E+τ
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hW : 0 ≤ E^2*(1+4*E) := by positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 2)
  let d := n + max (1000*p) 1010
  refine ⟨4*d,?_⟩
  intro X hX i j c α w b
  have hX₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 2).trans hX
  let q := X^d
  let f := (j.factorial:ℝ)^2
  have hq : 1 ≤ q := one_le_pow₀ hX₁
  have hq₀ := zero_le_one.trans hq
  have hF : 1 ≤ f := one_le_pow₀ (show (1:ℝ) ≤ j.factorial by exact_mod_cast Nat.factorial_pos j)
  have hXβ := one_le_pow₀ hX₁ (n := 1010)
  have hL : L ≤ X^n := hn.le.trans (pow_le_pow_left₀ (by norm_num) hX _)
  have dom {a : ℝ} {m : ℕ} (ha : a ≤ L) (hm : m ≤ max (1000*p) 1010) : a*X^m ≤ q := by
    dsimp only [q,d]; rw [pow_add]
    exact mul_le_mul (ha.trans hL) (pow_le_pow_right₀ hX₁ hm) (pow_nonneg (zero_le_one.trans hX₁) _) (by positivity)
  have const {a : ℝ} (ha : a ≤ L) : a ≤ q := by simpa only [pow_zero,mul_one] using dom ha (Nat.zero_le _)
  have hc : c ≤ q := by
    dsimp only [c]; rw [← pow_mul]
    exact dom (by dsimp only [L]; linarith) (le_max_left _ _)
  have hβ : (angularWidth X)⁻¹ = X^1010 := inv_inv _
  have hb : b ≤ q*q^j*f := by
    have hBq := const (show B ≤ L by dsimp only [L]; linarith)
    have hBr := dom (show B ≤ L by dsimp only [L]; linarith) (le_max_right _ _)
    calc
      b = B*(B*X^1010)^j*f := by dsimp only [b,f]; rw [hβ,pow_succ,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hBq (pow_le_pow_left₀ (by positivity) hBr j) (by positivity) hq₀) (sq_nonneg _)
  have hw : w ≤ q*q^j*f := by
    have hw₀ : E^2*(1+4*α) ≤ q := by
      apply le_trans _ (dom (show E^2*(1+4*E) ≤ L by dsimp only [L]; linarith) (le_max_right _ _))
      dsimp only [α]; rw [hβ]; nlinarith only [mul_nonneg (sq_nonneg E) (sub_nonneg.mpr hXβ)]
    have hr : 5*α ≤ q := by
      dsimp only [α]; rw [hβ,← mul_assoc]
      exact dom (by dsimp only [L]; linarith) (le_max_right _ _)
    have hα : 0 ≤ α := by dsimp only [α]; rw [hβ]; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul hw₀ (pow_le_pow_left₀ (by positivity) hr _) (by positivity) hq₀) (sq_nonneg _)
  have unit : 1 ≤ q*q^j*f := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ hq)) hF
  have lift : q*q^j*f ≤ q*(q*q^j*f) := le_mul_of_one_le_left (zero_le_one.trans unit) hq
  have htq := const (show τ ≤ L by dsimp only [L]; linarith)
  have hSum : b+1+τ*w ≤ q^3*q^j*f := by
    have ht := mul_le_mul htq hw (by dsimp only [w,α]; rw [hβ]; positivity) hq₀
    have h3 := const (show (3:ℝ) ≤ L by dsimp only [L]; linarith)
    calc
      _ ≤ 3*(q*(q*q^j*f)) := by linarith only [hb.trans lift,unit.trans lift,ht]
      _ ≤ q*(q*(q*q^j*f)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have hfac : (j.factorial:ℝ)^2*(i.factorial:ℝ)^2 ≤ ((i+j).factorial:ℝ)^2 := by
    rw [mul_comm,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i j)
  calc
    _ ≤ q*(q^3*q^j*f)*q^i*(i.factorial:ℝ)^2 := by
      have hc₀ : 0 ≤ c := mul_nonneg hC (pow_nonneg (by positivity) _)
      have hs₀ : 0 ≤ b+1+τ*w := by dsimp only [b,w,α]; rw [hβ]; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hc hSum hs₀ hq₀)
        (pow_le_pow_left₀ hc₀ hc _) (pow_nonneg hc₀ _) (by positivity)) (sq_nonneg _)
    _ = q^(4+j+i)*((j.factorial:ℝ)^2*(i.factorial:ℝ)^2) := by dsimp only [f]; simp only [pow_add]; ring
    _ ≤ q^(4*(i+j+1))*((i+j).factorial:ℝ)^2 := mul_le_mul (pow_le_pow_right₀ hq (by omega)) hfac (by positivity) (by positivity)
    _ = _ := by dsimp only [q]; rw [← pow_mul]; congr 2 <;> ring

end ChaplyginBlowup.Seed
