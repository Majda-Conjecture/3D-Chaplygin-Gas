import ChaplyginBlowup.SeedWeightedParentCompositionCost
import ChaplyginBlowup.SeedFlowSpatialOrderAbsorption
import ChaplyginBlowup.DerivativeWeight

/-! The scalar budget for eq:full-flow-composition. The estimate can be
used for the velocity, its material acceleration, and each column of a
flow matrix. Both factors carrying high derivatives are the actual
norms in the one-high-factor composition estimate. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

private theorem seed_weight_mono_parameters (r : ℕ) {a b L M : ℝ}
    (ha : a ≤ b) (hL : 0 ≤ L) (hLM : L ≤ M) : weight r a L ≤ weight r b M := by
  unfold weight
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL hLM r) (sq_nonneg _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (by positivity)))
    (Real.exp_pos _).le (mul_nonneg (pow_nonneg (hL.trans hLM) _) (sq_nonneg _))

set_option maxHeartbeats 10000000 in
theorem uniform_parent_composition_cost {T a R B Bflow speed K H L A c : ℝ}
    (ht : 0 < T) (ha : 0 ≤ a) (hu : a ≤ 3/2) (hr : 1 ≤ R) (sp : 0 ≤ speed)
    (oneK : 1 ≤ K) (logK : Real.log K ≤ Bflow) (oneH : 1 ≤ H) (oneL : 1 ≤ L)
    (nonA : 0 ≤ A) (hc : 0 < c) (material : Real.log H+Real.log L+A ≤ c*(1+B)) :
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let radius := (1+speed*T/R)^a
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ V A' : ℝ, 1 ≤ V ∧ 0 ≤ A' ∧ Real.log V+A' ≤ 50*(41+c)*(1+C) ∧
      ∀ (r : ℕ),
      let m := r-1
      let J := (1+speed*T/R)^(2*a)*(6*K^3)
      let U := 1+K
      let G := H*weight 1 A L
      let size := H*weight r A L
      let W := (r.factorial:ℝ)^2*Real.exp (40*C*(r:ℝ)^16)
      let C₀ := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
      let N := (univ : Finset (OrderedFinpartition r)).filter fun p => 2 ≤ p.length
      (if r ≤ 1 then 2*K*J^(1/2:ℝ)*size else
        G*W+(N.card:ℝ)*(J^(1/2:ℝ)*C₀^(r+1)*(2*(m:ℝ)+|a|/R)^((m:ℝ)^2/2)*U^r)*(size+G*W)) ≤
        V*weight r A' 1 := by
  intro D radius C
  let d := speed*T/R
  let J := (1+d)^(2*a)*(6*K^3)
  let G := H*weight 1 A L
  let q := (41+c)*(1+C)
  let low := 2*K*J^(1/2:ℝ)*G
  let V := max 3 low
  have d₀ : 0 ≤ d := div_nonneg (mul_nonneg sp ht.le) (zero_le_one.trans hr)
  have base : 1 ≤ 1+d := le_add_of_nonneg_right d₀
  have rad₁ : 1 ≤ radius := Real.one_le_rpow base ha
  have D₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have positiveD := Real.log_nonneg D₁
  have positiveR := Real.log_nonneg rad₁
  have positiveT := Real.log_nonneg (le_add_of_nonneg_right ht.le : 1 ≤ 1+T)
  have lim : 1 ≤ C ∧ B ≤ C ∧ Bflow ≤ C ∧ 9+Real.log D ≤ C ∧ Real.log radius ≤ C := by
    dsimp only [C]
    have a₀ := le_max_left (0:ℝ) B
    have a₁ := le_max_right (0:ℝ) B
    have b₀ := le_max_left (0:ℝ) Bflow
    have b₁ := le_max_right (0:ℝ) Bflow
    refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨oneC,bc,fc,dc,rc⟩ := lim
  have c₀ := zero_le_one.trans oneC
  have cC := mul_nonneg hc.le (add_nonneg zero_le_one c₀)
  have forty : 40*C ≤ q := by dsimp only [q]; nlinarith only [cC,c₀]
  have cq : C ≤ q := by linarith only [forty,c₀]
  have oneQ := oneC.trans cq
  have q₀ := zero_le_one.trans oneQ
  have budget : Real.log H+Real.log L+A ≤ q := material.trans
    ((mul_le_mul_of_nonneg_left (add_le_add_right bc 1) hc.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 41))
        (add_nonneg zero_le_one c₀)))
  have hp := zero_lt_one.trans_le oneH
  have lp := zero_lt_one.trans_le oneL
  have kp := zero_lt_one.trans_le oneK
  have logH := Real.log_nonneg oneH
  have logL := Real.log_nonneg oneL
  have divided : A ≤ q ∧ Real.log L ≤ q := ⟨by linarith only [budget,logL,logH],
    by linarith only [budget,nonA,logH]⟩
  have eqG : G = H*(L*Real.exp A) := by simp [G,weight]
  have hgH : H ≤ G := by
    rw [eqG]
    exact le_mul_of_one_le_right hp.le (one_le_mul_of_one_le_of_one_le oneL (Real.one_le_exp nonA))
  have gp := hp.trans_le hgH
  have logG : Real.log G ≤ q := by
    rw [eqG,Real.log_mul hp.ne' (mul_pos lp (Real.exp_pos _)).ne',
      Real.log_mul lp.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith only [budget]
  have asExp {v : ℝ} (pos : 0 < v) (cost : Real.log v ≤ q) : v ≤ Real.exp q :=
    (Real.exp_log pos).symm.le.trans (Real.exp_le_exp.mpr cost)
  have kq := logK.trans (fc.trans cq)
  have rq := rc.trans cq
  have posBase := zero_lt_one.trans_le base
  have posR := zero_lt_one.trans_le rad₁
  have jp : 0 < J := mul_pos (Real.rpow_pos_of_pos posBase _) (by positivity)
  have lowPos : 0 < low := by dsimp only [low]; positivity
  have jcost : Real.log J = 2*Real.log radius+Real.log 6+3*Real.log K := by
    dsimp only [J]
    rw [Real.log_mul (Real.rpow_pos_of_pos posBase _).ne' (by positivity : (6:ℝ)*K^3 ≠ 0),
      Real.log_rpow posBase,Real.log_mul (by norm_num : (6:ℝ) ≠ 0) (pow_pos kp _).ne',Real.log_pow]
    change 2*a*Real.log (1+d) + (Real.log 6+(3:ℝ)*Real.log K) =
      2*Real.log ((1+d)^a)+Real.log 6+3*Real.log K
    rw [Real.log_rpow posBase]
    ring
  have priceLow : Real.log low ≤ 10*q := by
    dsimp only [low]
    rw [Real.log_mul (by positivity) gp.ne',Real.log_mul (by positivity) (Real.rpow_pos_of_pos jp _).ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) kp.ne',Real.log_rpow jp,jcost]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),logG,rq,kq,oneQ]
  have priceV : Real.log V ≤ 10*q := by
    rcases le_total low 3 with h | h
    · rw [show V=3 from max_eq_left h]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),oneQ]
    · exact (congrArg Real.log (show V=low from max_eq_right h)).le.trans priceLow
  have absA : |a| ≤ 3/2 := by simpa only [abs_of_nonneg ha] using hu
  refine ⟨V,40*q,(by norm_num : (1:ℝ) ≤ 3).trans (le_max_left _ _),by positivity,?_,?_⟩
  · change Real.log V+40*q ≤ 50*(41+c)*(1+C)
    calc
      _ ≤ 50*q := by linarith only [priceV]
      _ = _ := by dsimp only [q]; ring
  intro r m Jr Wdim lowGrad fieldSize Wx C₀ groups

  have w₁ : 1 ≤ weight r (40*q) 1 := by
    have fac : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    simpa only [weight,one_pow,one_mul] using
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) fac)
        (Real.one_le_exp (by positivity : 0 ≤ 40*q*(r:ℝ)^16))
  by_cases h : r ≤ 1
  · rw [if_pos h]
    have size : H*weight r A L ≤ G := by
      interval_cases r
      · simpa [weight] using hgH
      · exact le_rfl
    exact (mul_le_mul_of_nonneg_left size (by positivity)).trans
      ((le_max_right (3:ℝ) low).trans (le_mul_of_one_le_right (by linarith only [le_max_left (3:ℝ) low] : 0 ≤ V) w₁))
  rw [if_neg h]
  have two : 2 ≤ r := by omega
  let pre := radius*(Real.exp q)^(9*(r+1))*Real.exp ((9+Real.log D)*((r:ℝ)+1)^4)
  let y := r-1
  let P := (univ : Finset (OrderedFinpartition r)).filter fun p => 2 ≤ p.length
  let dim := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^y)*max 1 ‖spatialOperatorEntries‖
  let coeff := (P.card:ℝ)*(J^(1/2:ℝ)*dim^(r+1)*(2*(y:ℝ)+|a|/R)^((y:ℝ)^2/2)*(1+K)^r)
  let large := G*weight r (max A (40*C)) L
  have nonCoeff : 0 ≤ coeff := by
    dsimp only [coeff,dim]
    positivity
  have expOne : 2 ≤ Real.exp q := by linarith only [Real.add_one_le_exp q,oneQ]
  have preOne : 1 ≤ pre := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le rad₁ (one_le_pow₀ (one_le_two.trans expOne)))
    (Real.one_le_exp (mul_nonneg (by linarith only [positiveD]) (by positivity)))
  have matrixEq : dim = D*(3:ℝ)^y := by dsimp only [dim,D]; ring
  have priceCoeff : coeff ≤ pre := by
    have measured := weighted_parent_composition_factor (r := r) d₀ hr absA oneK expOne (asExp kp kq) two
    dsimp only [coeff]
    rw [matrixEq]
    convert measured using 1 <;> dsimp only [P,y,J,pre,D,radius,d] <;> ring
  have capSize : H*weight r A L ≤ large := mul_le_mul hgH
    (seed_weight_mono_parameters r (le_max_left _ _) lp.le le_rfl)
    (by dsimp only [weight]; positivity) gp.le
  have capW : G*((r.factorial:ℝ)^2*Real.exp (40*C*(r:ℝ)^16)) ≤ large := by
    simpa only [large,weight,one_pow,one_mul] using (mul_le_mul_of_nonneg_left
      (seed_weight_mono_parameters r (le_max_right A (40*C)) zero_le_one oneL) gp.le)
  have posLarge : 0 ≤ large := by dsimp only [large,weight]; positivity
  have yOne : 1 ≤ (r:ℝ) := by exact_mod_cast (one_le_two.trans two)
  have absorption := weighted_displacement_absorb_order (r := r) (one_le_two.trans two) oneQ
    (by norm_num : (0:ℝ) ≤ 1) posR.le gp.le lp.le (one_le_two.trans expOne)
    (asExp posR rq) (asExp gp logG) (asExp lp divided.2) (max_le divided.1 forty) (dc.trans cq)
  have pays : pre*large ≤ weight r (40*q) 1 := calc
    _ ≤ pre*(1*((r:ℝ)*large)) := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using le_mul_of_one_le_left posLarge yOne) (zero_le_one.trans preOne)
    _ ≤ _ := by simpa only [pre,large,weight,one_pow,one_mul] using absorption
  have pure := le_mul_of_one_le_left posLarge preOne
  change G*((r.factorial:ℝ)^2*Real.exp (40*C*(r:ℝ)^16)) +
    coeff*(H*weight r A L+G*((r.factorial:ℝ)^2*Real.exp (40*C*(r:ℝ)^16))) ≤ _
  calc
    _ ≤ pre*large+pre*(large+large) := add_le_add (capW.trans pure)
      ((mul_le_mul_of_nonneg_left (add_le_add capSize capW) nonCoeff).trans
        (mul_le_mul_of_nonneg_right priceCoeff (add_nonneg posLarge posLarge)))
    _ = 3*(pre*large) := by ring
    _ ≤ V*weight r (40*q) 1 := mul_le_mul (le_max_left _ _) pays
      (mul_nonneg (zero_le_one.trans preOne) posLarge) (by linarith only [le_max_left (3:ℝ) low] : 0 ≤ V)

end ChaplyginBlowup.Seed
