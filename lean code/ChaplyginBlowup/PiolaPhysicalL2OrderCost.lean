import ChaplyginBlowup.CorrectedMaterialMatrixOrder
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Collect the two orders in the physical Piola readout. A high
matrix or inverse-flow norm is paid only once against fixed low data. -/
noncomputable section
open MeasureTheory
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem two_terms_le_next {x u v f : ℝ} (hx : 2 ≤ x) (hf : 0 ≤ f)
    {i : ℕ} (hu : u ≤ x^i*f) (hv : v ≤ x^i*f) : u+v ≤ x^(i+1)*f := by
  have hx₀ := zero_le_two.trans hx
  calc
    _ ≤ x^i*f+x^i*f := add_le_add hu hv
    _ = (x^i*f)*2 := by ring
    _ ≤ (x^i*f)*x := mul_le_mul_of_nonneg_left hx (mul_nonneg (pow_nonneg hx₀ _) hf)
    _ = _ := by rw [pow_succ]; ring

private theorem scale_terms_le {x u v f : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v)
    {i j : ℕ} (hu : u ≤ x^i) (hV : v ≤ x^j*f) : u*v ≤ x^(i+j)*f := by
  rw [pow_add,mul_assoc]
  exact mul_le_mul hu hV hv (pow_nonneg hx _)

set_option maxHeartbeats 2200000 in
theorem piolaPhysicalL2_low_high_cost {κ ω B F H α ell v₀ v ξ₀ ξ rate k₀ k n₀ n
    coeff₀ coeff cf ch tm₀ tm p₀ p flow₀ flow rateMatrix : ℝ}
    (hκ : 2 ≤ κ) (hω : κ ≤ ω) (hB : 0 ≤ B) (hF : 0 ≤ F) (hH : 0 ≤ H) (hBF : B*F ≤ H)
    (hα : 0 ≤ α) (hακ : α ≤ κ) (hell : 0 ≤ ell) (hellα : ell*α ≤ 1)
    (hPos : 0 ≤ k₀ ∧ 0 ≤ k ∧ 0 ≤ n₀ ∧ 0 ≤ n ∧ 0 ≤ coeff₀ ∧ 0 ≤ coeff ∧
      0 ≤ p₀ ∧ 0 ≤ p ∧ 0 ≤ flow₀ ∧ 0 ≤ flow ∧ 0 ≤ rateMatrix)
    (hk₀ : k₀ ≤ κ) (hk : k ≤ ω) (hn₀ : n₀ ≤ κ) (hn : n ≤ ω)
    (hCoeff₀ : coeff₀ ≤ κ) (hCoeff : coeff ≤ ω*B) (hp₀ : p₀ ≤ κ*F) (hp : p ≤ ω*H)
    (hFlow₀ : flow₀ ≤ κ) (hFlow : flow ≤ ω) (hMat : rateMatrix ≤ ω^2)
    (hLo : cf = n₀*(p₀+k₀*(2*coeff₀*p₀)))
    (hHi : ch = n*(p+k*(coeff*p₀+coeff₀*p)))
    (hTm₀ : tm₀ = flow₀*cf) (hTm : tm = flow*(ch+B*cf))
    (hv₀ : v₀ ≤ tm₀) (hv : v ≤ tm) (hξ₀ : ξ₀ ≤ α*tm₀) (hξ : ξ ≤ α*tm)
    (hNonneg : 0 ≤ ξ ∧ 0 ≤ ξ₀ ∧ 0 ≤ v)
    (hRate : rate ≤ n*(v+rateMatrix*(ξ+B*ξ₀))) :
    v₀ ≤ κ^7*F ∧ v ≤ ω^8*H ∧ ell*ξ ≤ ω^8*H ∧ rate ≤ ω^14*H ∧
      v+rate+ell*ξ ≤ ω^16*H := by
  rcases hPos with ⟨hk₀p,hkp,hn₀p,hnp,hc₀p,hcp,hp₀p,hpp,ht₀p,htp,hrp⟩
  obtain ⟨hξp,hξ₀p,hvp⟩ := hNonneg
  have hκ₁ := one_le_two.trans hκ
  have hω₂ := hκ.trans hω
  have hω₁ := one_le_two.trans hω₂
  have hκ₀ := zero_le_one.trans hκ₁
  have hω₀ := zero_le_one.trans hω₁
  have lift {x f : ℝ} (hx : 1 ≤ x) (hf : 0 ≤ f) {i j : ℕ} (hij : i ≤ j) :
      x^i*f ≤ x^j*f := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx hij) hf
  have hiLow {i : ℕ} : B*(κ^i*F) ≤ ω^i*H := calc
    _ = κ^i*(B*F) := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hκ₀ hω _) hBF (mul_nonneg hB hF) (pow_nonneg hω₀ _)
  have scale {x u v f : ℝ} {i : ℕ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hu : u ≤ x) (h : v ≤ x^i*f) :
      u*v ≤ x^(i+1)*f := by
    simpa only [pow_one,Nat.add_comm 1 i] using scale_terms_le hx hv (i := 1) (by simpa only [pow_one] using hu) h
  have hl₁ : 2*coeff₀*p₀ ≤ κ^3*F :=
    scale_terms_le hκ₀ hp₀p (i := 2) (j := 1) (by simpa only [pow_two] using mul_le_mul hκ hCoeff₀ hc₀p hκ₀)
      (by simpa only [pow_one] using hp₀)
  have hl₂ : k₀*(2*coeff₀*p₀) ≤ κ^4*F := scale hκ₀ (by positivity) hk₀ hl₁
  have hl₃ : p₀ ≤ κ^4*F := (by simpa only [pow_one] using hp₀ : p₀ ≤ κ^1*F).trans (lift hκ₁ hF (by decide))
  have hlo : cf ≤ κ^6*F := hLo.trans_le (scale hκ₀ (by positivity) hn₀ (two_terms_le_next hκ hF hl₃ hl₂))
  have hh₁ : coeff*p₀ ≤ ω^2*H := calc
    _ ≤ (ω*B)*(κ*F) := mul_le_mul hCoeff hp₀ hp₀p (mul_nonneg hω₀ hB)
    _ = ω*(B*(κ^1*F)) := by rw [pow_one]; ring
    _ ≤ ω*(ω^1*H) := mul_le_mul_of_nonneg_left hiLow hω₀
    _ = _ := by ring
  have hh₂ : coeff₀*p ≤ ω^2*H :=
    scale hω₀ hpp (hCoeff₀.trans hω) (by simpa only [pow_one] using hp : p ≤ ω^1*H)
  have hh₃ := scale hω₀ (by positivity : 0 ≤ coeff*p₀+coeff₀*p) hk (two_terms_le_next hω₂ hH hh₁ hh₂)
  have hp' : p ≤ ω^4*H := (by simpa only [pow_one] using hp : p ≤ ω^1*H).trans (lift hω₁ hH (by decide))
  have hhi : ch ≤ ω^6*H := hHi.trans_le (scale hω₀ (by positivity) hn (two_terms_le_next hω₂ hH hp' hh₃))
  have hcf : 0 ≤ cf := by rw [hLo]; positivity
  have hch : 0 ≤ ch := by rw [hHi]; positivity
  have ht₀ : tm₀ ≤ κ^7*F := hTm₀.trans_le (scale hκ₀ hcf hFlow₀ hlo)
  have ht : tm ≤ ω^8*H := hTm.trans_le (scale hω₀ (add_nonneg hch (mul_nonneg hB hcf)) hFlow
    (two_terms_le_next hω₂ hH hhi ((mul_le_mul_of_nonneg_left hlo hB).trans hiLow)))
  have hv' := hv.trans ht
  have hdamp : ell*ξ ≤ ω^8*H := calc
    _ ≤ ell*(α*tm) := mul_le_mul_of_nonneg_left hξ hell
    _ = (ell*α)*tm := (mul_assoc _ _ _).symm
    _ ≤ 1*(ω^8*H) := mul_le_mul hellα ht (by rw [hTm]; positivity) zero_le_one
    _ = _ := one_mul _
  have hξs : ξ ≤ ω^9*H := hξ.trans (scale hω₀ (by rw [hTm]; positivity) (hακ.trans hω) ht)
  have hξl : ξ₀ ≤ κ^8*F := hξ₀.trans (scale hκ₀ (by rw [hTm₀]; positivity) hακ ht₀)
  have hm₁ := two_terms_le_next hω₂ hH hξs
    (((mul_le_mul_of_nonneg_left hξl hB).trans hiLow).trans (lift hω₁ hH (by decide : 8 ≤ 9)))
  have hm₂ : rateMatrix*(ξ+B*ξ₀) ≤ ω^12*H := scale_terms_le hω₀ (add_nonneg hξp (mul_nonneg hB hξ₀p)) hMat hm₁
  have hr : rate ≤ ω^14*H := hRate.trans (scale hω₀ (by positivity) hn (two_terms_le_next hω₂ hH
    (hv'.trans (lift hω₁ hH (by decide : 8 ≤ 12))) hm₂))
  exact ⟨hv₀.trans ht₀,hv',hdamp,hr,two_terms_le_next hω₂ hH
    (two_terms_le_next hω₂ hH (hv'.trans (lift hω₁ hH (by decide : 8 ≤ 14))) hr)
    (hdamp.trans (lift hω₁ hH (by decide : 8 ≤ 15)))⟩

set_option maxHeartbeats 2600000 in
theorem piolaPhysicalL2_original_cost (b a d₀ d₁ s : ℕ) (D : ℝ) (hD : 0 < D) :
    ∃ d : ℕ, ∀ {P T r : ℝ}, 2 ≤ P → 0 < T → 0 ≤ r → T/Real.pi ≤ P^a →
    ∀ {m : ℕ}, b ≤ m → ∀ {B F H A₀ A₁ l h v₀ v ξ₀ ξ rate : ℝ},
    0 ≤ B → 0 ≤ F → 0 ≤ H → B*F ≤ H → 0 ≤ A₀ → 0 ≤ A₁ → 0 ≤ l → 0 ≤ h →
    0 ≤ ξ₀ → 0 ≤ ξ → 0 ≤ v →
    let θ := ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)
    let C (q : ℕ) := P^(q*(m+1))*Real.exp ((q:ℝ)*θ)
    A₀ ≤ P^a → A₁ ≤ C a*B → l ≤ P^a*F → h ≤ C a*H →
    let k (j : ℕ) := (2:ℝ)^j*((2:ℝ)^j*D)*(3:ℝ)^(j+1)
    let lo := (2:ℝ)^b*(l+k b*(2*A₀*l))
    let hi := (2:ℝ)^m*(h+k m*(A₁*l+A₀*h))
    let base := P^d₀*lo
    let top := C d₁*(hi+B*lo)
    v₀ ≤ base → v ≤ top → ξ₀ ≤ (T/Real.pi)*base → ξ ≤ (T/Real.pi)*top →
    rate ≤ (2:ℝ)^m*(v+(P^s*(correctedMatrixOrder m)^2)*(ξ+B*ξ₀)) →
    let ell := Real.pi/T*Real.exp (-r/2)
    v₀ ≤ P^d*F ∧ v ≤ C d*H ∧
      v+rate+ell*ξ ≤ C d*H := by
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  let e := 4*(b+1)+t+a+d₀+d₁+s+3
  refine ⟨16*e,?_⟩
  intro P T r hP hT hr hTime m hbm B F H A₀ A₁ l h v₀ v ξ₀ ξ rate hB hF hH hBF
    hAl hAh hl hh hξ₀ hξ hv θ C hA₀ hA₁ hlow hhigh k lo hi base top hv₀ hv' hξl hξh hRate ell
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hθ : 0 ≤ θ := mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  let κ := P^e
  let ω := C e
  have cap {i : ℕ} (hi : i ≤ e) : P^i ≤ κ := pow_le_pow_right₀ hP₁ hi
  have hκ : 2 ≤ κ := hP.trans (by simpa only [pow_one] using cap (show 1 ≤ e by dsimp only [e]; omega))
  have hω : κ ≤ ω := (pow_le_pow_right₀ hP₁ (Nat.le_mul_of_pos_right e (Nat.succ_pos m))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hθ)))
  have capHi {i : ℕ} (hi : i ≤ e) : C i ≤ ω := mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hi))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hθ)) (Real.exp_pos _).le (by positivity)
  have hd : D ≤ P^t := ht.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hk (j : ℕ) : k j ≤ P^(4*(j+1)+t) := by
    have hThree : (3:ℝ)^(j+1) ≤ P^(2*(j+1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
        ((by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) _
    have hTwo : (2:ℝ)^j ≤ P^j := pow_le_pow_left₀ zero_le_two hP _
    calc
      _ ≤ P^j*(P^j*P^t)*P^(2*(j+1)) := mul_le_mul
        (mul_le_mul hTwo (mul_le_mul hTwo hd hD.le (by positivity)) (by positivity) (by positivity))
        hThree (by positivity) (by positivity)
      _ = P^(j+(j+t)+2*(j+1)) := by simp only [pow_add]
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by omega)
  have capPm {i : ℕ} (hi : i ≤ e*(m+1)) : P^i ≤ ω :=
    (pow_le_pow_right₀ hP₁ hi).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg e) hθ)))
  have ht' : t ≤ t*(m+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  have hCost : 4*(m+1)+t ≤ e*(m+1) := calc
    _ ≤ (4+t)*(m+1) := by rw [Nat.add_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [e]; omega)
  have ha := cap (i := a) (by dsimp only [e]; omega)
  have hac := capHi (i := a) (by dsimp only [e]; omega)
  have hJ : (correctedMatrixOrder m)^2 ≤ ω := by
    rw [correctedMatrixOrder_eq_exp,← Real.exp_nat_mul]
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2 ≤ e by dsimp only [e]; omega) : (2:ℝ) ≤ (e:ℝ)) hθ)
    exact h.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hP₁))
  have hMat : P^s*(correctedMatrixOrder m)^2 ≤ ω^2 := by
    calc
      _ ≤ ω*ω := mul_le_mul ((cap (i := s) (by dsimp only [e]; omega)).trans hω)
        hJ (sq_nonneg _) ((zero_le_two.trans hκ).trans hω)
      _ = ω^2 := (pow_two _).symm
  have hDamp : ell*(T/Real.pi) ≤ 1 := calc
    _ = Real.exp (-r/2) := by dsimp only [ell]; field_simp [hT.ne',Real.pi_ne_zero]
    _ ≤ _ := Real.exp_le_one_iff.mpr (by linarith only [hr])
  obtain ⟨hb',hm',_,_,hFull⟩ := piolaPhysicalL2_low_high_cost (κ := κ) (ω := ω)
    (v₀ := v₀) (v := v) (ξ₀ := ξ₀) (ξ := ξ) (rate := rate) (k₀ := k b) (k := k m)
    (n₀ := (2:ℝ)^b) (n := (2:ℝ)^m) (coeff₀ := A₀) (coeff := A₁) (p₀ := l) (p := h)
    (flow₀ := P^d₀) (flow := C d₁) (cf := lo) (ch := hi) (tm₀ := base) (tm := top)
    (rateMatrix := P^s*(correctedMatrixOrder m)^2)
    hκ hω hB hF hH hBF (div_nonneg hT.le Real.pi_pos.le) (hTime.trans ha)
    (mul_nonneg (div_nonneg Real.pi_pos.le hT.le) (Real.exp_pos _).le) hDamp
    ⟨by dsimp only [k]; positivity,by dsimp only [k]; positivity,by positivity,by positivity,
      hAl,hAh,hl,hh,by positivity,by dsimp only [C]; positivity,by positivity⟩
    ((hk b).trans (cap (by dsimp only [e]; omega))) ((hk m).trans (capPm hCost))
    ((pow_le_pow_left₀ zero_le_two hP b).trans (cap (by dsimp only [e]; omega)))
    ((pow_le_pow_left₀ zero_le_two hP m).trans (capPm (by omega))) (hA₀.trans ha)
    (hA₁.trans (mul_le_mul_of_nonneg_right hac hB)) (hlow.trans (mul_le_mul_of_nonneg_right ha hF))
    (hhigh.trans (mul_le_mul_of_nonneg_right hac hH)) (cap (by dsimp only [e]; omega))
    (capHi (by dsimp only [e]; omega)) hMat rfl rfl rfl rfl hv₀ hv' hξl hξh ⟨hξ,hξ₀,hv⟩ hRate
  have hω₁ := (one_le_two.trans hκ).trans hω
  have hC16 : ω^16 = C (16*e) := by
    change (P^(e*(m+1))*Real.exp ((e:ℝ)*θ))^16 = P^(16*e*(m+1))*Real.exp (((16*e:ℕ):ℝ)*θ)
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.cast_mul]
    congr 2 <;> push_cast <;> ring
  have hκ16 : κ^7 ≤ P^(16*e) := by
    dsimp only [κ]
    rw [← pow_mul]
    exact pow_le_pow_right₀ hP₁ (by omega)
  exact ⟨hb'.trans (mul_le_mul_of_nonneg_right hκ16 hF),
    hm'.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hω₁ (by decide : 8 ≤ 16)).trans_eq hC16) hH),
    by rwa [← hC16]⟩

end ChaplyginBlowup.Acoustic
