import ChaplyginBlowup.DerivativeWeight
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Separate the derivative-weight exponent from the prefactor of the
actual mean solve. Both are fixed before choosing the new frequency. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

/-- The prefactor and exponent from the closed-slab right inverse and
its cylinder readout, with the radius `r` carried separately. -/
def closedProfileMeanArrayBudget (Cs Cd Ce T Plo A r H Bc Csrc aWt : ℝ)
    (bLin dHigh q : ℕ) : ℝ × ℝ :=
  let d₀ := bLin+2
  let A₀ := max A 33
  let A₁ := A₀+(1+A₀)
  let Fc := 3*Csrc*(r*Real.exp (Cd*(1+A₀)*2^16))
  let Vcap := 3*Csrc*(r^3*Real.exp (Cd*(1+A₀)*4^16))
  let traceCap := (2:ℝ)^d₀*(Fc*weight d₀ A₁ r)
  let Dbase := max 1 Ce*Real.sqrt T*((2:ℝ)^d₀*Fc+Bc*traceCap)
  let Dmix := max 1 Cs*Vcap
  let growthLoss := 9+(dHigh:ℝ)*(Real.log Plo*((d₀:ℝ)+1)^2+((d₀:ℝ)+1)^5)
  let timeFactor := (1+12*(6*(1+3*|aWt|)*H)*(q:ℝ))^q
  let Dh := ((Dbase+Dmix)*timeFactor)*(r^d₀*Real.exp (Cd*(1+A₁+growthLoss)*(1+(d₀:ℝ))^16))
  let Aout := A₁+(1+A₁+growthLoss)
  ((1+Real.sqrt (2*Real.pi))*Dh,Aout)

private theorem mul_le_exp_add {x y a b : ℝ} (hy : 0 ≤ y)
    (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) :
    x*y ≤ Real.exp (a+b) := by
  rw [Real.exp_add]
  exact mul_le_mul hx hy' hy (Real.exp_nonneg _)

private theorem add_le_exp_add_one {x y a : ℝ} (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) :
    x+y ≤ Real.exp (a+1) := by
  calc
    _ ≤ Real.exp a+Real.exp a := add_le_add hx hy
    _ = Real.exp a*2 := by ring
    _ ≤ _ := by rw [Real.exp_add]; gcongr; exact Real.exp_one_gt_two.le

private theorem pow_le_exp_mul {x a : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ Real.exp a) (m : ℕ) :
    x^m ≤ Real.exp ((m:ℝ)*a) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx₀ hx _

/-- If the old parameters are paid by a common input exponent `U`, the
actual mean budget pays a quadratic time-grade factor in its logarithm.
The coefficient of `U` depends only on the fixed linear-inverse shifts. -/
theorem closedProfileMeanArrayBudget_le (Cs Cd Ce aWt : ℝ) (bLin dHigh : ℕ)
    (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd) (hCe : 0 ≤ Ce) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T Plo A r H Bc Csrc U : ℝ} (q : ℕ),
      1 ≤ U → 0 ≤ T → T ≤ Real.exp U → 1 ≤ Plo → Real.log Plo ≤ U →
      0 ≤ A → A ≤ U → 1 ≤ r → r ≤ Real.exp U →
      0 ≤ H → H ≤ Real.exp U → 0 ≤ Bc → Bc ≤ Real.exp U → 0 ≤ Csrc → Csrc ≤ Real.exp U →
      let B := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc Csrc aWt bLin dHigh q
      B.1 ≤ Real.exp (C*((q:ℝ)+1)^2*U) ∧ 1+B.2 ≤ C*U := by
  let d₀ := bLin+2
  let D : ℝ := d₀
  let growth := 9+(dHigh:ℝ)*((D+1)^2+(D+1)^5)
  let cT := 1+12*(6*(1+3*|aWt|))
  let cR := 1+Real.sqrt (2*Real.pi)
  let cF := 5+35*Cd*4^16
  let cW := D+(d₀.factorial:ℝ)^2+69*D^16
  let cB := 6+2^d₀+Ce+cF+cW+Cs
  let cE := D+Cd*(70+growth)*(1+D)^16
  let c := cB+cF+1+cT+cR+cE+140+growth
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hgrowth : 0 ≤ growth := by dsimp only [growth]; positivity
  have hcT : 1 ≤ cT := le_add_of_nonneg_right (by positivity)
  have hcR : 0 ≤ cR := by dsimp only [cR]; positivity
  have hcF : 0 ≤ cF := by dsimp only [cF]; positivity
  have hcW : 0 ≤ cW := by dsimp only [cW]; positivity
  have hcB : 0 ≤ cB := by dsimp only [cB]; positivity
  have hcE : 0 ≤ cE := by dsimp only [cE]; positivity
  refine ⟨c,by dsimp only [c]; linarith,?_⟩
  intro T Plo A r H Bc Csrc U q hU hT hTU hPlo hLog hA hAU hr hrU hH hHU hBc hBcU hSrc hSrcU B
  let A₀ := max A 33
  let A₁ := A₀+(1+A₀)
  let L := 9+(dHigh:ℝ)*(Real.log Plo*(D+1)^2+(D+1)^5)
  let Fc := 3*Csrc*(r*Real.exp (Cd*(1+A₀)*2^16))
  let Vcap := 3*Csrc*(r^3*Real.exp (Cd*(1+A₀)*4^16))
  let traceCap := (2:ℝ)^d₀*(Fc*weight d₀ A₁ r)
  let Dbase := max 1 Ce*Real.sqrt T*((2:ℝ)^d₀*Fc+Bc*traceCap)
  let Dmix := max 1 Cs*Vcap
  let timeFactor := (1+12*(6*(1+3*|aWt|)*H)*(q:ℝ))^q
  let E := r^d₀*Real.exp (Cd*(1+A₁+L)*(1+D)^16)
  have hU₀ := zero_le_one.trans hU
  have hr₀ := zero_le_one.trans hr
  have hA₀ : A₀ ≤ 34*U := max_le (by linarith) (by linarith)
  have hA₁ : A₁ ≤ 69*U := by dsimp only [A₁]; linarith
  have hL : L ≤ growth*U := by
    dsimp only [L,growth]
    have hL₁ := mul_le_mul_of_nonneg_right hLog (sq_nonneg (D+1))
    have hL₂ := mul_le_mul_of_nonneg_left hU (pow_nonneg (by positivity : 0 ≤ D+1) 5)
    have hL₃ := mul_le_mul_of_nonneg_left (add_le_add hL₁ hL₂) (Nat.cast_nonneg dHigh : (0:ℝ) ≤ dHigh)
    linarith only [hL₃,hU]
  have hLast : Cd*(1+A₁+L)*(1+D)^16 ≤ Cd*(70+growth)*(1+D)^16*U := by
    calc
      _ ≤ Cd*((70+growth)*U)*(1+D)^16 := by gcongr; linarith only [hA₁,hL,hU]
      _ = _ := by ring
  have hPay : ∀ {x a : ℝ}, 0 ≤ x → x ≤ a → x ≤ Real.exp (a*U) := by
    intro x a hx ha
    have ha₀ := hx.trans ha
    exact ha.trans ((le_mul_of_one_le_right ha₀ hU).trans (by linarith only [Real.add_one_le_exp (a*U)]))
  have hConstant (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.exp (x*U) := hPay hx le_rfl
  have hShift (k : ℝ) (hk : 0 ≤ k) (hk₄ : k ≤ 4^16) :
      Cd*(1+A₀)*k ≤ (35*Cd*4^16)*U := by
    calc
      _ ≤ Cd*(35*U)*(4:ℝ)^16 := by
        have hStep : 1+A₀ ≤ 35*U := by linarith only [hA₀,hU]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hStep hCd) hk₄ hk (by positivity)
      _ = _ := by ring
  have hSrc₃ : 3*Csrc ≤ Real.exp (4*U) := by
    have h := mul_le_exp_add hSrc (hConstant 3 (by norm_num)) hSrcU
    convert h using 2 <;> ring
  have hFc : Fc ≤ Real.exp (cF*U) := by
    have h := mul_le_exp_add (mul_nonneg hr₀ (Real.exp_nonneg _)) hSrc₃
      (mul_le_exp_add (Real.exp_nonneg _) hrU (Real.exp_le_exp.mpr (hShift (2^16) (by norm_num) (by norm_num))))
    convert h using 2 <;> dsimp only [cF,Fc] <;> ring
  have hVcap : Vcap ≤ Real.exp ((cF+2)*U) := by
    have h := mul_le_exp_add (mul_nonneg (pow_nonneg hr₀ 3) (Real.exp_nonneg _)) hSrc₃
      (mul_le_exp_add (Real.exp_nonneg _) (pow_le_exp_mul hr₀ hrU 3)
        (Real.exp_le_exp.mpr (hShift (4^16) (by norm_num) le_rfl)))
    convert h using 2 <;> dsimp only [cF,Vcap] <;> push_cast <;> ring
  have hWeight : weight d₀ A₁ r ≤ Real.exp (cW*U) := by
    have hx := pow_le_exp_mul hr₀ hrU d₀
    have hy := hConstant ((d₀.factorial:ℝ)^2) (by positivity)
    have hz : A₁*D^16 ≤ (69*D^16)*U := by nlinarith only [mul_le_mul_of_nonneg_right hA₁ (pow_nonneg hD 16)]
    have h := mul_le_exp_add (Real.exp_nonneg _) (mul_le_exp_add (by positivity) hx hy) (Real.exp_le_exp.mpr hz)
    change r^d₀*(d₀.factorial:ℝ)^2*Real.exp (A₁*D^16) ≤ _
    convert h using 2 <;> dsimp only [cW,D] <;> ring
  have hE : E ≤ Real.exp (cE*U) := by
    have h := mul_le_exp_add (Real.exp_nonneg _) (pow_le_exp_mul hr₀ hrU d₀) (Real.exp_le_exp.mpr hLast)
    convert h using 2 <;> dsimp only [cE,E,D] <;> ring
  have hTrace : traceCap ≤ Real.exp (((2:ℝ)^d₀+cF+cW)*U) := by
    have h := mul_le_exp_add (by dsimp only [Fc]; unfold weight; positivity : 0 ≤ Fc*weight d₀ A₁ r)
      (hConstant ((2:ℝ)^d₀) (by positivity)) (mul_le_exp_add (by unfold weight; positivity) hFc hWeight)
    convert h using 2 <;> ring
  have hSumBase : (2:ℝ)^d₀*Fc+Bc*traceCap ≤ Real.exp (((2:ℝ)^d₀+cF+cW+2)*U) := by
    have hy : Bc*traceCap ≤ Real.exp (((2:ℝ)^d₀+cF+cW+1)*U) := by
      have h := mul_le_exp_add (by dsimp only [traceCap,Fc]; unfold weight; positivity : 0 ≤ traceCap) hBcU hTrace
      convert h using 2 <;> ring
    have hx := mul_le_exp_add (by dsimp only [Fc]; positivity : 0 ≤ Fc) (hConstant ((2:ℝ)^d₀) (by positivity)) hFc
    have hx' := hx.trans (Real.exp_le_exp.mpr
      (show (2:ℝ)^d₀*U+cF*U ≤ ((2:ℝ)^d₀+cF+cW+1)*U by nlinarith only [mul_nonneg hcW hU₀,hU]))
    exact (add_le_exp_add_one hx' hy).trans (Real.exp_le_exp.mpr (by nlinarith only [hU]))
  have hSqrt : Real.sqrt T ≤ Real.exp U := by
    rw [Real.sqrt_le_iff]
    exact ⟨Real.exp_nonneg _,hTU.trans (by simpa only [pow_one] using pow_le_pow_right₀ (Real.one_le_exp hU₀) (show 1 ≤ 2 by decide))⟩
  have hBase : Dbase ≤ Real.exp (cB*U) := by
    have hMax : max 1 Ce ≤ Real.exp (Ce*U) := max_le
      (Real.one_le_exp (mul_nonneg hCe hU₀)) (hConstant Ce hCe)
    have hx := mul_le_exp_add (Real.sqrt_nonneg T) hMax hSqrt
    have hy := mul_le_exp_add (by dsimp only [Fc,traceCap]; unfold weight; positivity :
      0 ≤ (2:ℝ)^d₀*Fc+Bc*traceCap) hx hSumBase
    exact hy.trans (Real.exp_le_exp.mpr (by dsimp only [cB]; nlinarith only [hU,mul_nonneg hCs hU₀]))
  have hMix : Dmix ≤ Real.exp (cB*U) := by
    have hMax : max 1 Cs ≤ Real.exp (Cs*U) := max_le
      (Real.one_le_exp (mul_nonneg hCs hU₀)) (hConstant Cs hCs)
    have hx := mul_le_exp_add (by dsimp only [Vcap]; positivity) hMax hVcap
    apply hx.trans (Real.exp_le_exp.mpr ?_)
    have hTwo : 0 ≤ (2:ℝ)^d₀*U := by positivity
    dsimp only [cB]
    nlinarith only [hU,hTwo,mul_nonneg hCe hU₀,mul_nonneg hcW hU₀]
  have hTimeFactor : timeFactor ≤ Real.exp ((q:ℝ)*((cT+1)*U+q)) := by
    let u := 12*(6*(1+3*|aWt|))
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have hq₀ : (0:ℝ) ≤ q := Nat.cast_nonneg q
    have hqExp : (q:ℝ) ≤ Real.exp (q:ℝ) := by linarith only [Real.add_one_le_exp (q:ℝ)]
    have hProd := mul_le_exp_add hq₀ (mul_le_exp_add hH (hConstant u hu) hHU) hqExp
    have hPayBase : 1+u*H*q ≤ Real.exp ((u*U+U+(q:ℝ))+1) :=
      add_le_exp_add_one (Real.one_le_exp (by positivity)) hProd
    have hPayBase' := hPayBase.trans (Real.exp_le_exp.mpr
      (show (u*U+U+(q:ℝ))+1 ≤ (cT+1)*U+q by dsimp only [u,cT]; linarith only [hU]))
    have h := pow_le_exp_mul (show 0 ≤ 1+u*H*q by positivity) hPayBase' q
    convert h using 2 <;> dsimp only [timeFactor,u] <;> ring
  refine ⟨?_,?_⟩
  · change cR*(((Dbase+Dmix)*timeFactor)*E) ≤ _
    have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
    have hTF : 0 ≤ timeFactor := by dsimp only [timeFactor]; positivity
    have hBase₀ : 0 ≤ Dbase := by
      apply mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.sqrt_nonneg _))
      dsimp only [Fc,traceCap]
      unfold weight
      positivity
    have hMix₀ : 0 ≤ Dmix := by
      apply mul_nonneg (zero_le_one.trans (le_max_left _ _))
      dsimp only [Vcap]
      positivity
    have hSum := add_le_exp_add_one hBase hMix
    have h := mul_le_exp_add (mul_nonneg (mul_nonneg (add_nonneg hBase₀ hMix₀) hTF) hE₀)
      (hConstant cR hcR) (mul_le_exp_add hE₀ (mul_le_exp_add hTF hSum hTimeFactor) hE)
    refine h.trans (Real.exp_le_exp.mpr ?_)
    let Q : ℝ := (q:ℝ)+1
    have hq₀ : (0:ℝ) ≤ q := Nat.cast_nonneg q
    have hQ : 1 ≤ Q := by dsimp only [Q]; linarith
    have hQ₂ : 1 ≤ Q^2 := one_le_pow₀ hQ
    have hqQ : (q:ℝ) ≤ Q^2 := by dsimp only [Q]; nlinarith only [hq₀,sq_nonneg (q:ℝ)]
    have hq₂Q : (q:ℝ)^2 ≤ Q^2 := by dsimp only [Q]; nlinarith only [hq₀]
    have hConst : cR*U+(cB*U+1)+cE*U ≤ (cB+1+cR+cE)*Q^2*U := by
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ₂
        (by positivity : 0 ≤ cB+1+cR+cE)) hU₀
      nlinarith only [h',hU]
    have hQTerm : (q:ℝ)*((cT+1)*U+q) ≤ (cT+2)*Q^2*U := by
      have hh := mul_le_mul_of_nonneg_right hqQ (by positivity : 0 ≤ (cT+1)*U)
      have hl := hq₂Q.trans (le_mul_of_one_le_right (sq_nonneg Q) hU)
      nlinarith only [hh,hl]
    have hc : (cB+1+cR+cE)+(cT+2) ≤ c := by dsimp only [c]; linarith only [hcF,hgrowth]
    exact (show _ ≤ ((cB+1+cR+cE)+(cT+2))*Q^2*U by nlinarith only [hConst,hQTerm]).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg Q)) hU₀)
  · change 1+(A₁+(1+A₁+L)) ≤ c*U
    dsimp only [c]
    nlinarith only [hU,hA₁,hL,mul_nonneg hcB hU₀,mul_nonneg hcF hU₀,
      mul_nonneg (zero_le_one.trans hcT) hU₀,mul_nonneg hcR hU₀,mul_nonneg hcE hU₀]

end ChaplyginBlowup.Acoustic
