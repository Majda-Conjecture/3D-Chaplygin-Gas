import Mathlib.Tactic

/-! The two-dimensional activation choice for the transverse ray ODE.
The calculation uses the positive endpoint quadratic form, with all
coefficients divided by the parent shear strength. See the Euler paper,
Section 4.2, https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=36.
-/

namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 2700000 in
/-- Coordinates of a transverse endpoint can be chosen with a positive
second velocity component and a nonpositive first one. -/
theorem exists_activation_coordinates {C a b d pp pq qp qq : ℝ} (hC : 1 ≤ C)
    (ha₀ : 0 ≤ a) (ha : a ≤ C) (hd₀ : 0 ≤ d) (hd : d ≤ C) (hb : |b| ≤ C)
    (hPSD : b^2 ≤ a*d) (hpp : pp < 0)
    (hppB : |pp| ≤ 1/(16*(C+1))) (hpqB : |pq| ≤ 1/(16*(C+1)))
    (hqpB : |qp| ≤ 1/(16*(C+1))) (hqqB : |qq| ≤ 1/(16*(C+1))) :
    ∃ y₁ y₂ : ℝ, |y₁|+|y₂| ≤ 4*C*(C+1)+1 ∧
      -(C+1) ≤ (a-pp)*y₁ + (b-pq)*y₂ ∧
      (a-pp)*y₁ + (b-pq)*y₂ ≤ 0 ∧
      1/(8*(C+1)) ≤ (b-1-qp)*y₁+(d-qq)*y₂ := by
  let ζ := 1/(16*(C+1))
  let u := a-pp
  have hC₀ : 0 < C := by linarith
  have hC1 : 0 < C+1 := by positivity
  have hζ₀ : 0 ≤ ζ := by dsimp only [ζ]; positivity
  have hζ : ζ ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 16*(C+1))).2
    linarith
  have hu : 0 < u := sub_pos.mpr (hpp.trans_le ha₀)
  have hUB : u ≤ C+1 := by
    have h := (abs_le.mp hppB).1
    change -ζ ≤ pp at h
    dsimp only [u]
    linarith
  have hTarget : 1/(8*(C+1)) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 8*(C+1))).2
    linarith
  by_cases hbCase : b ≤ 1/2
  · have hqp := (abs_le.mp hqpB).1
    change -ζ ≤ qp at hqp
    refine ⟨-1,0,?_,?_,?_,?_⟩
    · norm_num
      positivity
    · change -(C+1) ≤ u*(-1)+(b-pq)*0
      linarith
    · change u*(-1)+(b-pq)*0 ≤ 0
      linarith
    · nlinarith only [hqp,hbCase,hζ,hTarget]
  have hb' : 1/2 < b := lt_of_not_ge hbCase
  let g := b-pq
  let v := b-1-qp
  have hua : a ≤ u := by dsimp only [u]; linarith
  have hA : 1/(4*C) ≤ a := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 4*C)).2
    have hs : (1/2:ℝ)^2 ≤ b^2 := pow_le_pow_left₀ (by norm_num) hb'.le 2
    have hD := hPSD.trans (mul_le_mul_of_nonneg_left hd ha₀)
    nlinarith only [hs,hD]
  have hUL := hA.trans hua
  have hγ : |g| ≤ C+1 :=
    (abs_sub _ _).trans (add_le_add hb (hpqB.trans (hζ.trans (by norm_num))))
  have hY : |(-g/u)| ≤ 4*C*(C+1) := by
    rw [abs_div,abs_neg,abs_of_pos hu]
    apply (div_le_iff₀ hu).2
    calc
      _ ≤ C+1 := hγ
      _ = (4*C*(C+1)) * (1/(4*C)) := by field_simp [hC₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hUL (by positivity)
  have hP : u*(-g/u)+g*1 = 0 := by field_simp [hu.ne']; ring
  have hSchur : 0 ≤ d-b^2/u := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hu).2
    rw [mul_comm d u]
    exact hPSD.trans (mul_le_mul_of_nonneg_right hua hd₀)
  have hError : |b*(pq+qp)-pq-qp*pq| ≤ (2*C+1+ζ)*ζ := by
    calc
      _ ≤ |b*(pq+qp)-pq|+|qp*pq| := abs_sub _ _
      _ ≤ |b*(pq+qp)|+|pq|+|qp*pq| := add_le_add (abs_sub _ _) le_rfl
      _ = |b| * |pq+qp| + |pq| + |qp| * |pq| := by rw [abs_mul,abs_mul]
      _ ≤ C*(ζ+ζ)+ζ+ζ*ζ := by
        exact add_le_add (add_le_add (mul_le_mul hb
          ((abs_add_le _ _).trans (add_le_add hpqB hqpB)) (abs_nonneg _) hC₀.le) hpqB)
          (mul_le_mul hqpB hpqB (abs_nonneg _) hζ₀)
      _ = _ := by ring
  have hError' : |b*(pq+qp)-pq-qp*pq| ≤ 1/8 := by
    refine hError.trans ?_
    calc
      _ ≤ (2*C+2)*ζ := mul_le_mul_of_nonneg_right (by linarith) hζ₀
      _ = _ := by dsimp only [ζ]; field_simp [hC1.ne']; ring
  have hNum : 1/4 ≤ b^2-v*g := by
    have he : b^2-v*g = b + (b*(pq+qp)-pq-qp*pq) := by dsimp only [v,g]; ring
    rw [he]
    linarith only [hb',(abs_le.mp hError').1]
  have hR : 1/(4*(C+1)) ≤ (b^2-v*g)/u := by
    apply (le_div_iff₀ hu).2
    calc
      _ ≤ (1/(4*(C+1))) * (C+1) := mul_le_mul_of_nonneg_left hUB (by positivity)
      _ = 1/4 := by field_simp [hC1.ne']
      _ ≤ _ := hNum
  have hVelocity : v*(-g/u)+(d-qq)*1 = (d-b^2/u) - qq + (b^2-v*g)/u := by
    field_simp [hu.ne']
    ring
  have hHz : 1/(8*(C+1)) ≤ 1/(4*(C+1))-ζ := by
    have h₁ : 1/(8*(C+1)) = 2*ζ := by dsimp only [ζ]; field_simp [hC1.ne']; ring
    have h₂ : 1/(4*(C+1)) = 4*ζ := by dsimp only [ζ]; field_simp [hC1.ne']; ring
    rw [h₁,h₂]
    linarith
  have hqq := (abs_le.mp hqqB).2
  change qq ≤ ζ at hqq
  refine ⟨-g/u,1,?_,?_,hP.le,?_⟩
  · simpa only [abs_one] using add_le_add hY (le_rfl (a := (1:ℝ)))
  · change -(C+1) ≤ u*(-g/u)+g*1
    rw [hP]
    linarith
  · change _ ≤ v*(-g/u)+(d-qq)*1
    rw [hVelocity]
    linarith only [hSchur,hR,hHz,hqq]

end ChaplyginBlowup.Ray
