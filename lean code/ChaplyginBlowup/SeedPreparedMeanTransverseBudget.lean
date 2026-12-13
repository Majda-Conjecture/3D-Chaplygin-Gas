import ChaplyginBlowup.SeedMeanTimeBudgetPolynomial
import ChaplyginBlowup.SeedGevreyParameterPolynomial

/-! One polynomial in the incoming profile bound controls both the mean scalar
and its positive time derivatives in the finite step. -/
noncomputable section
namespace ChaplyginBlowup.Seed

theorem mean_transverse_step_budget (k ds dt : ℕ) {c Cm Cf P Ps B Pt : ℝ}
    (hc : 0 ≤ c) (hP : 0 ≤ P) (hs : 0 ≤ Ps) (hb : 0 ≤ B) (hf : 0 ≤ Cf) (ht : 0 ≤ Pt)
    (hm : 0 ≤ Cm) :
    ∃ A : ℝ, ∃ e : ℕ, 0 < A ∧ ∀ {H : ℝ}, 1 ≤ H →
      ∀ {Q C₀ C₁ : ℝ}, 0 ≤ Q → 0 ≤ C₀ → 0 ≤ C₁ →
      let g := c*(Cm*H^3)
      Q ≤ P*(1+2*(2*H)) → C₀ ≤ P*g →
      C₁ ≤ P*(g+c*meanProfileTimeBudget k 1 H)*(1+2*(2*H)) →
      Ps*(1+C₀+C₁+g+Q+2*(2*H))^ds ≤ A*H^e ∧
      Pt*(B+C₀+C₁+Q+Cf*H^4+2*(2*H))^dt ≤ A*H^e := by
  let X : Polynomial ℝ := Polynomial.X
  let g := Polynomial.C c*(Polynomial.C Cm*X^3)
  let gd := Polynomial.C c*(Polynomial.C (meanProfileTimeBudget k 1 1)*X^4)
  let q := Polynomial.C P*(1+2*(2*X))
  let c₀ := Polynomial.C P*g
  let c₁ := Polynomial.C P*(g+gd)*(1+2*(2*X))
  let s := 1+c₀+c₁+g+q+2*(2*X)
  let t := Polynomial.C B+c₀+c₁+q+Polynomial.C Cf*X^4+2*(2*X)
  let cost := Polynomial.C Ps*s^ds+Polynomial.C Pt*t^dt
  obtain ⟨A,hA,bound⟩ := exists_seedPolynomial_powerBound cost
  refine ⟨A,cost.natDegree,hA,?_⟩
  intro H hH Q C₀ C₁ hQ h₀ h₁ gH qm zm om
  have hH₀ := zero_le_one.trans hH
  have gh : g.eval H = gH := by simp [g,gH,X]
  have qh : Q ≤ q.eval H := by simpa [q,X] using qm
  have zh : C₀ ≤ c₀.eval H := by simpa [c₀,gh] using zm
  have qd := meanProfileTimeBudget_le_quartic k 1 hH
  have oh : C₁ ≤ c₁.eval H := by
    have add := add_le_add (le_refl gH) (mul_le_mul_of_nonneg_left qd hc)
    have rate := om.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left add hP)
      (show 0 ≤ 1+2*(2*H) by positivity))
    simpa [c₁,gd,gh,X] using rate
  have sterm : 1+C₀+C₁+gH+Q+2*(2*H) ≤ s.eval H := by
    simp only [s,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat,gh,X,Polynomial.eval_X]
    linarith only [zh,oh,qh]
  have tterm : B+C₀+C₁+Q+Cf*H^4+2*(2*H) ≤ t.eval H := by
    simp only [t,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_ofNat,X,Polynomial.eval_X]
    linarith only [zh,oh,qh]
  have gpos : 0 ≤ gH := mul_nonneg hc (mul_nonneg hm (pow_nonneg hH₀ _))
  have spos : 0 ≤ 1+C₀+C₁+gH+Q+2*(2*H) := by positivity
  have tpos : 0 ≤ B+C₀+C₁+Q+Cf*H^4+2*(2*H) := by positivity
  have srate := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ spos sterm ds) hs
  have trate := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tpos tterm dt) ht
  have both : Ps*(s.eval H)^ds+Pt*(t.eval H)^dt ≤ A*H^cost.natDegree := by
    simpa only [cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] using bound H hH
  exact ⟨srate.trans ((le_add_of_nonneg_right (mul_nonneg ht (pow_nonneg (tpos.trans tterm) _))).trans both),
    trate.trans ((le_add_of_nonneg_left (mul_nonneg hs (pow_nonneg (spos.trans sterm) _))).trans both)⟩

end ChaplyginBlowup.Seed
