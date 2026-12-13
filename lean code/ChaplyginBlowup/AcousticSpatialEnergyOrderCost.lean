import ChaplyginBlowup.AcousticSpatialEnergy

/-! The radial energy constant and the coordinate sum have the growth
allowed in the weighted inverse recurrence. All four source bounds use
the same right-hand side. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Helmholtz

set_option maxHeartbeats 13500000 in
theorem exists_acousticSpatialEnergy_order_cost_bound
    {cMin cMax δ C : ℝ} (hMin : 0 < cMin) (hMax : cMin ≤ cMax)
    (hδ : 0 < δ) (hC : 0 < C) (a₀ e : ℕ) :
    ∃ d : ℕ, ∀ {T P α D Cflux Cext Ccomm Cpressure : ℝ}, 2 ≤ P → |α| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → 0 ≤ D → ∀ n : ℕ,
    let F := P^(e*(n+2))*Real.exp ((e:ℝ)*((n:ℝ)+2)^4)
    Cflux ≤ F*D → Cext ≤ F*D → Ccomm ≤ F*D → Cpressure ≤ F*D →
    let A := 2+3*Real.sqrt 3*((cMin^2)⁻¹+3*cMax^2+1)+
      (cMax+cMin⁻¹+massEstimateConstant*(cMax+cMax^3))*(|α| / 2)
    let M := C*Real.exp (C*(A^(4/3:ℝ)*δ^(4/3:ℝ)+A)*((n:ℝ)+1)^(4/3:ℝ))
    let cost := (3:ℝ)^(n+1)*(Real.sqrt T*(Cext+6*Cflux+Ccomm)+
      massEstimateConstant*(Cpressure+Real.sqrt T*(12*Cflux)))
    M*cost ≤ P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4)*D := by
  let mass := massEstimateConstant
  have hmass : 0 ≤ mass := massEstimateConstant_pos.le
  have hMax₀ := hMin.le.trans hMax
  let rate := cMax+cMin⁻¹+mass*(cMax+cMax^3)
  let base := 2+3*Real.sqrt 3*((cMin^2)⁻¹+3*cMax^2+1)
  let Amax := base+rate*(3/4:ℝ)
  let g := C*(Amax^(4/3:ℝ)*δ^(4/3:ℝ)+Amax)
  let L := 8+13*mass
  have hRate : 0 ≤ rate := by dsimp only [rate]; positivity
  have hBase : 0 ≤ base := by dsimp only [base]; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C*L) (by norm_num : (1:ℝ) < 2)
  obtain ⟨j,hj⟩ := exists_nat_ge g
  let d := e+j+k+a₀+2
  refine ⟨d,?_⟩
  intro T P α D Cflux Cext Ccomm Cpressure hP hα hT hD n F hFlux hExt hComm hPressure A M cost
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hFD : 0 ≤ F*D := mul_nonneg hF hD
  have hT₀ : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hTa : 1 ≤ P^a₀ := one_le_pow₀ hP₁
  have hA₀ : 0 ≤ A := add_nonneg hBase (mul_nonneg hRate (div_nonneg (abs_nonneg _) (by norm_num)))
  have hA : A ≤ Amax := add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith only [hα]) hRate)
  have hExp : Real.exp (C*(A^(4/3:ℝ)*δ^(4/3:ℝ)+A)*((n:ℝ)+1)^(4/3:ℝ)) ≤
      Real.exp ((j:ℝ)*((n:ℝ)+2)^4) := by
    have hG : C*(A^(4/3:ℝ)*δ^(4/3:ℝ)+A) ≤ (j:ℝ) :=
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA₀ hA (by norm_num))
          (Real.rpow_nonneg hδ.le _)) hA) hC.le).trans hj
    have hPower : ((n:ℝ)+1)^(4/3:ℝ) ≤ ((n:ℝ)+2)^4 := calc
      _ ≤ ((n:ℝ)+2)^(4/3:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith only []) (by norm_num)
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le _ (by norm_num)
        have h := Nat.cast_nonneg (α := ℝ) n
        linarith only [h]
    exact Real.exp_le_exp.mpr (mul_le_mul hG hPower (by positivity) (Nat.cast_nonneg _))
  have hSource₁ : Real.sqrt T*(Cext+6*Cflux+Ccomm) ≤ 8*(P^a₀*(F*D)) := calc
    _ ≤ Real.sqrt T*(F*D+6*(F*D)+F*D) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hExt (mul_le_mul_of_nonneg_left hFlux (by norm_num))) hComm) hT₀
    _ = 8*(Real.sqrt T*(F*D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hFD) (by norm_num)
  have hFluxTime : Real.sqrt T*(12*Cflux) ≤ P^a₀*(12*(F*D)) := by
    calc
      _ ≤ Real.sqrt T*(12*(F*D)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hFlux (by norm_num)) hT₀
      _ ≤ _ := mul_le_mul_of_nonneg_right hT (mul_nonneg (by norm_num) hFD)
  have hSource₂ : Cpressure+Real.sqrt T*(12*Cflux) ≤ 13*(P^a₀*(F*D)) := calc
    _ ≤ P^a₀*(F*D)+P^a₀*(12*(F*D)) := add_le_add
      (hPressure.trans (le_mul_of_one_le_left hFD hTa))
      hFluxTime
    _ = _ := by ring
  have hCount : (3:ℝ)^(n+1) ≤ P^(2*(n+1)) := calc
    _ ≤ (P^2)^(n+1) := pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) _
    _ = _ := (pow_mul _ _ _).symm
  have hCost : cost ≤ (P^(2*(n+1))*L)*(P^a₀*(F*D)) := calc
    _ ≤ (3:ℝ)^(n+1)*(8*(P^a₀*(F*D))+mass*(13*(P^a₀*(F*D)))) :=
      mul_le_mul_of_nonneg_left (add_le_add hSource₁ (mul_le_mul_of_nonneg_left hSource₂ hmass)) (by positivity)
    _ = ((3:ℝ)^(n+1)*L)*(P^a₀*(F*D)) := by dsimp only [L]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount (by
      dsimp only [L]; positivity)) (by positivity)
  let x := ((n:ℝ)+2)^4
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hjd : j+e ≤ d := by dsimp only [d]; omega
  have hPow : k+a₀+2*(n+1)+e*(n+2) ≤ d*(n+2) := by
    have hFixed : k+a₀ ≤ (k+a₀)*(n+2) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (k+a₀) (show 1 ≤ n+2 by omega)
    have hTwo : 2*(n+1) ≤ 2*(n+2) := by omega
    have hGrowth : e+(k+a₀)+2 ≤ d := by dsimp only [d]; omega
    have hSafe := Nat.mul_le_mul_right (n+2) hGrowth
    rw [Nat.add_mul,Nat.add_mul] at hSafe
    omega
  have hCL : C*L ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hM : M ≤ C*Real.exp ((j:ℝ)*x) := mul_le_mul_of_nonneg_left hExp hC.le
  calc
    _ ≤ M*((P^(2*(n+1))*L)*(P^a₀*(F*D))) := mul_le_mul_of_nonneg_left hCost (by dsimp only [M]; positivity)
    _ ≤ (C*Real.exp ((j:ℝ)*x))*((P^(2*(n+1))*L)*(P^a₀*(F*D))) :=
      mul_le_mul_of_nonneg_right hM (by dsimp only [L]; positivity)
    _ = (C*L)*(P^(2*(n+1))*P^a₀*F*Real.exp ((j:ℝ)*x)*D) := by ring
    _ ≤ P^k*(P^(2*(n+1))*P^a₀*F*Real.exp ((j:ℝ)*x)*D) :=
      mul_le_mul_of_nonneg_right hCL (by positivity)
    _ = P^(k+a₀+2*(n+1)+e*(n+2))*Real.exp (((j:ℝ)+e)*x)*D := by
      dsimp only [F,x]
      rw [pow_add P (k+a₀+2*(n+1)) (e*(n+2)),pow_add P (k+a₀) (2*(n+1)),
        pow_add P k a₀,add_mul (j:ℝ) (e:ℝ),Real.exp_add]
      ring
    _ ≤ P^(d*(n+2))*Real.exp ((d:ℝ)*x)*D := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ hP₁ hPow)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hjd) hx))
        (Real.exp_pos _).le (pow_nonneg hP₀ _)) hD

/-- At the fixed orders of the inverse estimate, all four source bounds can
use a single polynomial in the background budget. -/
theorem exists_acousticSpatialEnergy_fixedOrder_cost_bound
    {cMin cMax δ C : ℝ} (hMin : 0 < cMin) (hMax : cMin ≤ cMax)
    (hδ : 0 < δ) (hC : 0 < C) (b a₀ e : ℕ) :
    ∃ d : ℕ, ∀ {T P α D Cflux Cext Ccomm Cpressure : ℝ}, 2 ≤ P → |α| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → 0 ≤ D → ∀ n ≤ b,
    Cflux ≤ P^e*D → Cext ≤ P^e*D → Ccomm ≤ P^e*D → Cpressure ≤ P^e*D →
    let A := 2+3*Real.sqrt 3*((cMin^2)⁻¹+3*cMax^2+1)+
      (cMax+cMin⁻¹+massEstimateConstant*(cMax+cMax^3))*(|α| / 2)
    let M := C*Real.exp (C*(A^(4/3:ℝ)*δ^(4/3:ℝ)+A)*((n:ℝ)+1)^(4/3:ℝ))
    let cost := (3:ℝ)^(n+1)*(Real.sqrt T*(Cext+6*Cflux+Ccomm)+
      massEstimateConstant*(Cpressure+Real.sqrt T*(12*Cflux)))
    M*cost ≤ P^d*D := by
  obtain ⟨d,hCost⟩ := exists_acousticSpatialEnergy_order_cost_bound hMin hMax hδ hC a₀ e
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.exp ((d:ℝ)*((b:ℝ)+2)^4))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨d*(b+2)+k,?_⟩
  intro T P α D Cflux Cext Ccomm Cpressure hP hα hT hD n hnb hFl hExt hComm hPressure A M cost
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hSource : P^e*D ≤ (P^(e*(n+2))*Real.exp ((e:ℝ)*((n:ℝ)+2)^4))*D := by
    refine mul_le_mul_of_nonneg_right (?_ : P^e ≤ _) hD
    exact (pow_le_pow_right₀ hP₁ (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left e (show 1 ≤ n+2 by omega))).trans
        (le_mul_of_one_le_right (pow_nonneg hP₀ _) (Real.one_le_exp (by positivity)))
  have hBudget := hCost hP hα hT hD n (hFl.trans hSource) (hExt.trans hSource)
    (hComm.trans hSource) (hPressure.trans hSource)
  have hnb' : (n:ℝ)+2 ≤ (b:ℝ)+2 := add_le_add (by exact_mod_cast hnb) le_rfl
  have hExp : Real.exp ((d:ℝ)*((n:ℝ)+2)^4) ≤ P^k :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hnb' 4) (Nat.cast_nonneg _))).trans
      (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k))
  calc
    _ ≤ P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4)*D := hBudget
    _ ≤ (P^(d*(b+2))*P^k)*D := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left d (Nat.add_le_add_right hnb 2)))
        hExp (Real.exp_pos _).le (pow_nonneg hP₀ _)) hD
    _ = P^(d*(b+2)+k)*D := by rw [pow_add]

/-- The genuine radial moment may have any fixed nonnegative upper bound.
The exponent is chosen before the time interval, radius, order and sources.
This scalar lemma does not assert that the four source budgets are available. -/
theorem exists_acousticSpatialEnergy_fixedMoment_order_cost_bound
    {cMin cMax Q C : ℝ} (hMin : 0 < cMin) (hMax : cMin ≤ cMax)
    (hQ : 0 ≤ Q) (hC : 0 < C) (a₀ e : ℕ) :
    ∃ d : ℕ, ∀ {T R L P α D Cflux Cext Ccomm Cpressure : ℝ},
    0 ≤ T → 0 < R → T ≤ R → 0 ≤ L → T*L^(4/3:ℝ) ≤ Q →
    2 ≤ P → |α| ≤ (3:ℝ)/2 → Real.sqrt T ≤ P^a₀ → 0 ≤ D →
    0 ≤ Cflux → 0 ≤ Cext → 0 ≤ Ccomm → 0 ≤ Cpressure → ∀ n : ℕ,
    let F := P^(e*(n+2))*Real.exp ((e:ℝ)*((n:ℝ)+2)^4)
    Cflux ≤ F*D → Cext ≤ F*D → Ccomm ≤ F*D → Cpressure ≤ F*D →
    let amp := 2+3*Real.sqrt 3*((cMin^2)⁻¹+3*cMax^2+1)*((n:ℝ)+1)
    let rate := (cMax+cMin⁻¹+massEstimateConstant*(cMax+cMax^3))*(|α|/2)/R
    let M := C*Real.exp (C*T*amp^(4/3:ℝ)*L^(4/3:ℝ)+C*T*rate)
    let cost := (3:ℝ)^(n+1)*(Real.sqrt T*(Cext+6*Cflux+Ccomm)+
      massEstimateConstant*(Cpressure+Real.sqrt T*(12*Cflux)))
    M*cost ≤ P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4)*D := by
  let δ := Q+1
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ₁ : 1 ≤ δ := by dsimp only [δ]; linarith only [hQ]
  have hQδ : Q ≤ δ^(4/3:ℝ) := by
    have hδpow : δ ≤ δ^(4/3:ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hδ₁ (by norm_num : (1:ℝ) ≤ 4/3))
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans hδpow
  obtain ⟨d,hd⟩ := exists_acousticSpatialEnergy_order_cost_bound hMin hMax hδ hC a₀ e
  refine ⟨d,?_⟩
  intro T R L P α D Cflux Cext Ccomm Cpressure hT hR hTR hL hMoment hP hα hTs hD
    hFl₀ hExt₀ hComm₀ hPressure₀ n F hFl hExt hComm hPressure amp rate M cost
  have hGrowth := radial_acousticFlux_growth_le (α := α) hT hR hTR hMin hMax hC.le
    (Real.rpow_nonneg hδ.le _) hL (hMoment.trans hQδ) n
  have hCost : 0 ≤ cost := by
    have hm := massEstimateConstant_pos.le
    dsimp only [cost]
    positivity
  exact (mul_le_mul_of_nonneg_right hGrowth hCost).trans
    (hd hP hα hTs hD n hFl hExt hComm hPressure)

end ChaplyginBlowup.Acoustic
