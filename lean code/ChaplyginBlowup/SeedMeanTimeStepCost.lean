import ChaplyginBlowup.SeedGevreyParameterPolynomial
import ChaplyginBlowup.SoundSymmetricEvolution

/-! A polynomial envelope for a positive-time induction step in the
linear mean equation. All sums are finite and independent of Mach. -/
noncomputable section
open Finset
namespace ChaplyginBlowup.Seed
open Acoustic

theorem mean_time_step_cost (n : ℕ) {s P : ℝ} (hs : 0 ≤ s) (hP : 0 < P) (d : ℕ) :
    ∃ E : ℝ, ∃ e : ℕ, 0 < E ∧ ∀ x ≥ 1, ∀ {M A F R C Q : ℝ},
      0 ≤ M → 0 ≤ A → 0 ≤ F → 0 ≤ R → 0 ≤ C → 0 ≤ Q →
      M ≤ x → A ≤ x → F ≤ x → R ≤ x → C ≤ P*x^d → Q ≤ P*x^d →
      let K := M+A+C
      let r := R+Q
      let D := 4*r*K
      let S := s*(1+8*r+(4*r)^2*4)*K
      let h (i : Fin 3) := ‖soundPrincipal (axis i)‖*(‖soundRest‖+S)*D
      let W := ∑ i : Fin 3, ∑ j ∈ range (n+2), ((n+1).choose j:ℝ)*(h i+h i)
      K+(F+W) ≤ E*x^e ∧ 8*r ≤ E*x^e := by
  let X := (Polynomial.X : Polynomial ℝ)
  let Y := Polynomial.C P*X^d
  let Kp := X+X+Y
  let rP := X+Y
  let Dp := 4*rP*Kp
  let Sp := Polynomial.C s*(1+8*rP+(4*rP)^2*4)*Kp
  let Hp (i : Fin 3) := Polynomial.C ‖soundPrincipal (axis i)‖*(Polynomial.C ‖soundRest‖+Sp)*Dp
  let Wp := ∑ i : Fin 3, ∑ j ∈ range (n+2), Polynomial.C ((n+1).choose j:ℝ)*(Hp i+Hp i)
  let b := Kp+(X+Wp)+8*rP
  obtain ⟨E,hE,bound⟩ := exists_seedPolynomial_powerBound b
  refine ⟨E,b.natDegree,hE,?_⟩
  intro x hx M A F R C Q hM hA hF hR hC hQ m a f r c q K r₀ D S h W
  have hx₀ := zero_le_one.trans hx
  have ky : K ≤ Kp.eval x := by
    simpa only [K,Kp,Y,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X] using add_le_add (add_le_add m a) c
  have ry : r₀ ≤ rP.eval x := by
    simpa only [r₀,rP,Y,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X] using add_le_add r q
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hr : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have rpos : 0 ≤ rP.eval x := hr.trans ry
  have kpos : 0 ≤ Kp.eval x := hk.trans ky
  have dd : D ≤ Dp.eval x := by
    simp [Dp,D,Polynomial.eval_mul]
    gcongr <;> positivity
  have sg : S ≤ Sp.eval x := by
    simp [Sp,S,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow]
    gcongr <;> positivity
  have hd : 0 ≤ D := by dsimp only [D]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have spos : 0 ≤ Sp.eval x := hS.trans sg
  have hi (i : Fin 3) : h i ≤ (Hp i).eval x := by
    simp [h,Hp,Polynomial.eval_mul,Polynomial.eval_add]
    gcongr <;> positivity
  have hw : W ≤ Wp.eval x := by
    simp only [W,Wp,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (add_le_add (hi i) (hi i)) (Nat.cast_nonneg _)
  have hW : 0 ≤ W := by
    dsimp only [W,h]; positivity
  have hb := bound x hx
  have eval : b.eval x = Kp.eval x+(x+Wp.eval x)+8*rP.eval x := by
    simp [b,X,Polynomial.eval_mul,Polynomial.eval_add]
  rw [eval] at hb
  constructor <;> linarith

end ChaplyginBlowup.Seed
