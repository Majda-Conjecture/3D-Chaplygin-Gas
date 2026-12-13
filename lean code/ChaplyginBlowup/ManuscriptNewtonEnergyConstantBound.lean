import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry

/-! The explicit unweighted energy inverse admits a common polynomial
bound on the trial data used to choose the spatial weight radius. -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal
namespace ChaplyginBlowup.Acoustic
open Variational Helmholtz

set_option maxHeartbeats 15000000 in
theorem ManuscriptNewtonTrialLowGeometry.energyConstant_le_pow
    {T d D C κ P : ℝ} (hP : 2 ≤ P) (hT : 0 ≤ T) (hd : 0 < d) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hκ : 0 < κ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hTP : T ≤ P) (hdP : d⁻¹ ≤ P) (hDP : D ≤ P) (hCP : C ≤ P) (hκP : κ⁻¹ ≤ P)
    (hMP : massEstimateConstant ≤ P)
    (hVP : lpNorm (velocityJacobian v) ⊤ (slabVolume T) ≤ P)
    (hGP : lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ P)
    (hExp : Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ P) :
    ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v ≤ P^39 := by
  let V := lpNorm (velocityJacobian v) ⊤ (slabVolume T)
  let Γ := lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T)
  let K := 2*V
  let M := K+Γ
  let Vd := V+Γ/2
  let Rγ := ManuscriptNewtonTrialLowGeometry.massIntegral T c v
  let ell := (T/Real.pi)*Real.exp (Rγ/2)
  let J := (Real.sqrt D⁻¹)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*V)*(1+T*Vd)))
  let S := (2*C*((d^2)⁻¹+massEstimateConstant)*Real.sqrt T)*(D^2+1)
  let Z := M*Real.sqrt (D⁻¹)⁻¹*((1+M*ell)*(ell/κ))
  let W := 2*(Real.sqrt d⁻¹+(Real.sqrt d⁻¹*K*Real.sqrt T)*S)
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hPow {m n : ℕ} (h : m ≤ n) : P^m ≤ P^n := pow_le_pow_right₀ hP₁ h
  have h1 (m : ℕ) : 1 ≤ P^m := one_le_pow₀ hP₁
  have hp {m n : ℕ} {a b : ℝ} (ha : a ≤ P^m) (hb : b ≤ P^n) (hb₀ : 0 ≤ b) :
      a*b ≤ P^(m+n) := by
    rw [pow_add]
    exact mul_le_mul ha hb hb₀ (pow_nonneg hP₀ _)
  have ha {m : ℕ} {a b : ℝ} (ha : a ≤ P^m) (hb : b ≤ P^m) : a+b ≤ P^(m+1) := by
    rw [pow_succ]
    calc
      _ ≤ P^m+P^m := add_le_add ha hb
      _ = P^m*2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (pow_nonneg hP₀ _)
  have hTwo : (2:ℝ) ≤ P^1 := by simpa only [pow_one] using hP
  have hP2 : P ≤ P^2 := by simpa only [pow_one] using hPow (show 1 ≤ 2 by decide)
  have hSqrt {x : ℝ} (hx : x ≤ P) : Real.sqrt x ≤ P :=
    (Real.sqrt_le_sqrt (hx.trans hP2)).trans_eq (Real.sqrt_sq hP₀)
  have hT₁ : T ≤ P^1 := by simpa only [pow_one] using hTP
  have hκ₁ : κ⁻¹ ≤ P^1 := by simpa only [pow_one] using hκP
  have hC₁ : C ≤ P^1 := by simpa only [pow_one] using hCP
  have hV₁ : V ≤ P^1 := by simpa only [pow_one] using hVP
  have hExp₁ : Real.exp Rγ ≤ P^1 := by simpa only [pow_one] using hExp
  have hV₀ : 0 ≤ V := lpNorm_nonneg
  have hΓ₀ : 0 ≤ Γ := lpNorm_nonneg
  have hK₀ : 0 ≤ K := mul_nonneg zero_le_two hV₀
  have hM₀ : 0 ≤ M := add_nonneg hK₀ hΓ₀
  have hVd₀ : 0 ≤ Vd := add_nonneg hV₀ (div_nonneg hΓ₀ zero_le_two)
  have hEll₀ : 0 ≤ ell := mul_nonneg (div_nonneg hT Real.pi_pos.le) (Real.exp_nonneg _)
  have hK : K ≤ P^2 := hp hTwo hV₁ hV₀
  have hM : M ≤ P^3 := ha hK (hGP.trans hP2)
  have hVd : Vd ≤ P^2 := by
    have hHalf : Γ/2 ≤ P := by
      exact (div_le_self hΓ₀ (by norm_num)).trans hGP
    have hHalf₁ : Γ/2 ≤ P^1 := by simpa only [pow_one] using hHalf
    exact ha hV₁ hHalf₁
  have hSqrtT : Real.sqrt T ≤ P^1 := by simpa only [pow_one] using hSqrt hTP
  have hSqrtD : Real.sqrt D ≤ P^1 := by simpa only [pow_one] using hSqrt hDP
  have hSqrtd : Real.sqrt d⁻¹ ≤ P^1 := by simpa only [pow_one] using hSqrt hdP
  have hDraw : (d^2)⁻¹ ≤ P^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hdP 2
  have hDD : D^2 ≤ P^2 := pow_le_pow_left₀ hD hDP 2
  have hS₀ : 0 ≤ S := by
    dsimp only [S]
    have hMass := massEstimateConstant_pos.le
    positivity
  have hS : S ≤ P^9 :=
    hp (hp (hp (hp hTwo hC₁ hC)
      (ha hDraw (hMP.trans hP2)) (add_nonneg (inv_nonneg.mpr (sq_nonneg _)) massEstimateConstant_pos.le))
      hSqrtT (Real.sqrt_nonneg _)) (ha hDD (h1 2)) (by positivity)
  have hRatio : Real.sqrt T/κ ≤ P^2 := by
    rw [div_eq_mul_inv]
    exact hp hSqrtT hκ₁ (inv_nonneg.mpr hκ.le)
  have hTV : 1+T*V ≤ P^3 :=
    ha (h1 2) (hp hT₁ hV₁ hV₀)
  have hTVd : 1+T*Vd ≤ P^4 :=
    ha (h1 3) (hp hT₁ hVd hVd₀)
  have hJ : J ≤ P^12 := by
    dsimp only [J]
    rw [Real.sqrt_inv,inv_inv]
    have hInside : Real.sqrt T/κ*Real.exp Rγ*(1+T*V)*(1+T*Vd) ≤ P^10 :=
      hp (hp (hp hRatio hExp₁ (Real.exp_nonneg _)) hTV (by positivity)) hTVd (by positivity)
    exact hp hSqrtD (hp hTwo hInside (by positivity)) (by positivity)
  have hExpHalf : Real.exp (Rγ/2) ≤ P^1 := by
    have hSq : (Real.exp (Rγ/2))^2 = Real.exp Rγ := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [pow_one]
    by_contra! h
    nlinarith only [hSq,hExp,hP,mul_pos (sub_pos.mpr h) (Real.exp_pos (Rγ/2)),
      mul_nonneg (sub_nonneg.mpr h.le) hP₀]
  have hTPi : T/Real.pi ≤ P^1 :=
    (div_le_self hT (by linarith only [Real.pi_gt_three])).trans hT₁
  have hellP : ell ≤ P^2 := hp hTPi hExpHalf (Real.exp_nonneg _)
  have hMell : 1+M*ell ≤ P^6 := ha (h1 5) (hp hM hellP hEll₀)
  have hEllK : ell/κ ≤ P^3 := by
    rw [div_eq_mul_inv]
    exact hp hellP hκ₁ (inv_nonneg.mpr hκ.le)
  have hZ₀ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hZ : Z ≤ P^13 := by
    dsimp only [Z]
    rw [inv_inv]
    exact hp (hp hM hSqrtD (Real.sqrt_nonneg _))
      (hp hMell hEllK (div_nonneg hEll₀ hκ.le)) (by positivity)
  have hW₀ : 0 ≤ W := by dsimp only [W]; positivity
  have hW : W ≤ P^15 := by
    dsimp only [W]
    have hInside : Real.sqrt d⁻¹+(Real.sqrt d⁻¹*K*Real.sqrt T)*S ≤ P^14 :=
      ha (hSqrtd.trans (hPow (show 1 ≤ 13 by decide)))
        (hp (hp (hp hSqrtd hK hK₀) hSqrtT (Real.sqrt_nonneg _)) hS hS₀)
    exact hp hTwo hInside (by positivity)
  change S+(J+S*Z)*W ≤ P^39
  exact ha (hS.trans (hPow (show 9 ≤ 38 by decide)))
    (hp (ha (hJ.trans (hPow (show 12 ≤ 22 by decide))) (hp hS hZ hZ₀)) hW hW₀)

end ChaplyginBlowup.Acoustic
