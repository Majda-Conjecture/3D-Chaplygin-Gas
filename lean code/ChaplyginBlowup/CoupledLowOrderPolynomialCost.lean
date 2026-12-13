import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Polynomial bounds for the explicit low-order coupled inverse constants. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 5000000 in
/-- The two trace constants in the actual ordinary and acoustic solvers use
only low-order physical data. The bound is uniform in the original source. -/
theorem coupledComponentTraceCosts_le_pow (a₀ : ℕ) :
    let d := max 1 a₀*13
    ∀ {P T a κ r Kv Kd C cMin m Cmax : ℝ}, 2 ≤ P → 0 ≤ T → 0 < a → 0 < κ →
      0 ≤ Kv → 0 ≤ Kd → 0 ≤ C → 0 < cMin → 0 ≤ m → 0 ≤ Cmax →
      Real.sqrt T ≤ P^a₀ → Real.sqrt (a⁻¹) ≤ P^a₀ → κ⁻¹ ≤ P^a₀ →
      Real.exp r ≤ P^a₀ → Kv ≤ P^a₀ → Kd ≤ P^a₀ → C ≤ P^a₀ →
      cMin⁻¹ ≤ P^a₀ → m ≤ P^a₀ → Cmax ≤ P^a₀ →
      let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp r*(1+T*Kv)*(1+T*Kd)))
      let S₀ := (2*C*((cMin^2)⁻¹+m)*Real.sqrt T)*(Cmax^2+1)
      J₀ ≤ P^d ∧ S₀ ≤ P^d := by
  intro d P T a κ r Kv Kd C cMin m Cmax hP hT ha hκ hKv hKd hC hMin hm hMax
    hSqrt hMass hInv hExp hKv₀ hKd₀ hC₀ hMin₀ hm₀ hMax₀ J₀ S₀
  let U := P^max 1 a₀
  have hP₁ := one_le_two.trans hP
  have hU : 2 ≤ U := hP.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hP₁ (le_max_left 1 a₀))
  have hU₀ := zero_le_two.trans hU
  have hU₁ := one_le_two.trans hU
  have hLow : P^a₀ ≤ U := pow_le_pow_right₀ hP₁ (le_max_right _ _)
  have hU₂ : U ≤ U^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hU₁ (by decide : (1:ℕ) ≤ 2)
  have hT₂ : T ≤ U^2 := (Real.sqrt_le_iff.mp (hSqrt.trans hLow)).2
  have hMv : 1+T*Kv ≤ 2*U^3 := calc
    _ ≤ 1+U^2*U := add_le_add le_rfl (mul_le_mul hT₂ (hKv₀.trans hLow) hKv (pow_nonneg hU₀ _))
    _ = 1+U^3 := by ring
    _ ≤ U^3+U^3 := add_le_add (one_le_pow₀ hU₁) le_rfl
    _ = _ := by ring
  have hMd : 1+T*Kd ≤ 2*U^3 := calc
    _ ≤ 1+U^2*U := add_le_add le_rfl (mul_le_mul hT₂ (hKd₀.trans hLow) hKd (pow_nonneg hU₀ _))
    _ = 1+U^3 := by ring
    _ ≤ U^3+U^3 := add_le_add (one_le_pow₀ hU₁) le_rfl
    _ = _ := by ring
  have hJ : J₀ ≤ 8*U^10 := calc
    _ ≤ U*(2*(U*U*U*(2*U^3)*(2*U^3))) := by
      change (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp r*(1+T*Kv)*(1+T*Kd))) ≤ _
      rw [← Real.sqrt_inv,div_eq_mul_inv]
      gcongr <;> first
        | exact hMass.trans hLow | exact hSqrt.trans hLow | exact hInv.trans hLow
        | exact hExp.trans hLow | exact hMv | exact hMd
    _ = _ := by ring
  have hCS : (cMin^2)⁻¹+m ≤ 2*U^2 := calc
    _ ≤ U^2+U^2 := by
      rw [← inv_pow]
      exact add_le_add (pow_le_pow_left₀ (inv_nonneg.mpr hMin.le) (hMin₀.trans hLow) 2)
        ((hm₀.trans hLow).trans hU₂)
    _ = _ := by ring
  have hMax₂ : Cmax^2+1 ≤ 2*U^2 := calc
    _ ≤ U^2+U^2 := add_le_add (pow_le_pow_left₀ hMax (hMax₀.trans hLow) 2) (one_le_pow₀ hU₁)
    _ = _ := by ring
  have hS : S₀ ≤ 8*U^6 := calc
    _ ≤ (2*U*(2*U^2)*U)*(2*U^2) := by
      change (2*C*((cMin^2)⁻¹+m)*Real.sqrt T)*(Cmax^2+1) ≤ _
      gcongr <;> first | exact hC₀.trans hLow | exact hCS | exact hSqrt.trans hLow | exact hMax₂
    _ = _ := by ring
  have hTop : 8*U^10 ≤ P^d := calc
    _ ≤ U^3*U^10 := mul_le_mul_of_nonneg_right
      ((by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ zero_le_two hU _)) (pow_nonneg hU₀ 10)
    _ = P^d := by rw [← pow_add,show 3+10 = 13 by decide]; exact (pow_mul P _ _).symm
  exact ⟨hJ.trans hTop,hS.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hU₁ (by decide : (6:ℕ) ≤ 10)) (by norm_num)).trans hTop)⟩

set_option maxHeartbeats 5000000 in
/-- Bound the inverse trace and its ordinary-source operator with the
same low-order controls, uniformly before choosing the slab and forces. -/
theorem coupledOperatorCosts_le_pow (a₀ : ℕ) :
    let d := max 1 a₀*15
    ∀ {P T a b M K ell κ S₀ J₀ : ℝ}, 2 ≤ P → 0 ≤ T → 0 < a → 0 ≤ b → 0 < κ →
      0 ≤ M → 0 ≤ K → 0 ≤ ell → 0 ≤ S₀ → 0 ≤ J₀ →
      Real.sqrt T ≤ P^a₀ → Real.sqrt (a⁻¹) ≤ P^a₀ → Real.sqrt b ≤ P^a₀ →
      M ≤ P^a₀ → K ≤ P^a₀ → ell ≤ P^a₀ → κ⁻¹ ≤ P^a₀ → S₀ ≤ P^a₀ → J₀ ≤ P^a₀ →
      let Q₀ := 2*(Real.sqrt b+Real.sqrt b*K*Real.sqrt T*S₀)
      let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*Q₀
      Q₀ ≤ P^d ∧ I₀ ≤ P^d := by
  intro d P T a b M K ell κ S₀ J₀ hP hT ha hb hκ hM hK hell hS hJ
    ht ha₀ hb₀ hM₀ hK₀ hell₀ hκ₀ hS₀ hJ₀ Q₀ I₀
  let U := P^max 1 a₀
  have hP₁ := one_le_two.trans hP
  have hU : 2 ≤ U := hP.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hP₁ (le_max_left 1 a₀))
  have hU₀ := zero_le_two.trans hU
  have hU₁ := one_le_two.trans hU
  have hLow : P^a₀ ≤ U := pow_le_pow_right₀ hP₁ (le_max_right _ _)
  have hOne (i : ℕ) : 1 ≤ U^i := one_le_pow₀ hU₁
  have hPow {i j : ℕ} (h : i ≤ j) : U^i ≤ U^j := pow_le_pow_right₀ hU₁ h
  have hUle (i : ℕ) (h : 1 ≤ i) : U ≤ U^i := by simpa only [pow_one] using hPow h
  have hQ : Q₀ ≤ 4*U^4 := calc
    _ ≤ 2*(U+U*U*U*U) := by
      change 2*(Real.sqrt b+Real.sqrt b*K*Real.sqrt T*S₀) ≤ _
      gcongr <;> first
        | exact hb₀.trans hLow | exact hK₀.trans hLow
        | exact ht.trans hLow | exact hS₀.trans hLow
    _ = 2*(U+U^4) := by ring
    _ ≤ 2*(U^4+U^4) := mul_le_mul_of_nonneg_left (add_le_add (hUle 4 (by decide)) le_rfl) zero_le_two
    _ = _ := by ring
  have hVel : M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ)) ≤ 2*U^6 := calc
    _ ≤ U*U*((1+U*U)*(U*U)) := by
      rw [div_eq_mul_inv]
      gcongr <;> first
        | exact hM₀.trans hLow | exact ha₀.trans hLow
        | exact hell₀.trans hLow | exact hκ₀.trans hLow
    _ = U^4*(1+U^2) := by ring
    _ ≤ U^4*(U^2+U^2) := mul_le_mul_of_nonneg_left (add_le_add (hOne 2) le_rfl) (pow_nonneg hU₀ 4)
    _ = _ := by ring
  have hI : I₀ ≤ 13*U^11 := calc
    _ ≤ U+(U+U*(2*U^6))*(4*U^4) := by
      change S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*Q₀ ≤ _
      have hQ₀ : 0 ≤ Q₀ := by
        change 0 ≤ 2*(Real.sqrt b+Real.sqrt b*K*Real.sqrt T*S₀)
        positivity
      have hVel₀ : 0 ≤ M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ)) := by positivity
      exact add_le_add (hS₀.trans hLow) (mul_le_mul
        (add_le_add (hJ₀.trans hLow) (mul_le_mul (hS₀.trans hLow) hVel hVel₀ hU₀)) hQ hQ₀ (by positivity))
    _ = U+4*U^5+8*U^11 := by ring
    _ ≤ U^11+4*U^11+8*U^11 := by
      exact add_le_add (add_le_add (hUle 11 (by decide))
        (mul_le_mul_of_nonneg_left (hPow (show (5:ℕ) ≤ 11 by decide)) (by norm_num))) le_rfl
    _ = _ := by ring
  have hTop : 13*U^11 ≤ P^d := calc
    _ ≤ U^4*U^11 := mul_le_mul_of_nonneg_right
      ((by norm_num : (13:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ zero_le_two hU _)) (pow_nonneg hU₀ 11)
    _ = P^d := by rw [← pow_add,show 4+11 = 15 by decide]; exact (pow_mul P _ _).symm
  refine ⟨hQ.trans (le_trans ?_ hTop),hI.trans hTop⟩
  exact mul_le_mul (by norm_num) (hPow (show (4:ℕ) ≤ 11 by decide)) (pow_nonneg hU₀ 4) (by norm_num)

end ChaplyginBlowup.Acoustic
