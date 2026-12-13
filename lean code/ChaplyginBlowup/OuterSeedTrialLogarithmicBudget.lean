import ChaplyginBlowup.OuterSeedTrialExponentialBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The Newton neighborhood uses one logarithmic budget for the physical
time, the weighted graph and the actual finite seed's flow. -/
noncomputable section
namespace ChaplyginBlowup.Seed

/-- The power 18 bounds the data required by the prepared-profile
neighborhood. Its logarithmic growth depends on the fixed analytic
constants and the Mach exponent, independently of the truncation. -/
theorem seed_trial_logarithmic_budget
    {Rm freq G μ T R fixed Cjet F Bflow size M W γ : ℝ}
    (hRm : 0 ≤ Rm) (hf : 2 ≤ freq) (hG : 1 ≤ G)
    (hlog : Real.log freq ≤ G) (hμ : μ = freq^(-Rm))
    (hT : 1 ≤ T) (hTmax : T ≤ 6/μ)
    (hRmax : R ≤ freq^(9034*(1+Rm)))
    (hfixed : 0 ≤ fixed) (hjet : 0 ≤ Cjet) (hjet' : Cjet ≤ fixed)
    (hF : 0 ≤ F) (hF' : F ≤ freq^2)
    (hBflow' : Bflow ≤ T*(Cjet*(freq^6*size))*F^4)
    (hsize : 0 ≤ size) (hsize' : size ≤ Real.exp (2*G)) (hγ : 0 ≤ γ)
    (hM : 0 ≤ M) (hM' : M ≤ 1) (hW' : W ≤ fixed)
    (hE : Real.exp 1 ≤ fixed) :
    let K := Cjet*(freq^6*size)+M
    let Bphys := 18*(Real.log (6+fixed)+2+9034*(1+Rm)+Rm)
    ∃ P : ℝ, 2 ≤ P ∧ fixed ≤ P ∧ freq ≤ P ∧ Real.log P ≤ Bphys*G ∧
      P ≤ Real.exp (Bphys*G) ∧ size+Real.exp (-γ*G) ≤ P ∧
      max μ⁻¹ (max T (max K (max F (max Bflow (max R W))))) ≤ P ∧
      F*Real.exp 1 ≤ P ∧ 7 ≤ P ∧ 1+T+T⁻¹ ≤ P ∧
      ∀ δ : ℝ, δ ≤ 1 →
        let H := 3+(1+2+K)/(1/2:ℝ)+K*(1+2)/(1/2:ℝ)^2
        let A := K+(H+1)*δ
        A*(1+2)+3*2*A ≤ P := by
  intro K Bphys
  let r := 9034*(1+Rm)
  let d := 2+r+Rm
  let Y := (6+fixed)*Real.exp (d*G)
  let P := Y^18
  have r0 : 0 ≤ r := by dsimp only [r]; positivity
  have d0 : 0 ≤ d := by dsimp only [d]; positivity
  have g0 := zero_le_one.trans hG
  have h6 : 6 ≤ 6+fixed := le_add_of_nonneg_right hfixed
  have y6 : 6 ≤ Y := h6.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have y1 : 1 ≤ Y := (by norm_num : (1:ℝ) ≤ 6).trans y6
  have y0 := zero_le_one.trans y1
  have yfixed : fixed ≤ Y :=
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have powY (i : ℕ) (hi : i ≤ 18) : Y^i ≤ P := pow_le_pow_right₀ y1 hi
  have yP : Y ≤ P := by simpa only [pow_one] using powY 1 (by decide)
  have hz (s : ℝ) (hs : 0 ≤ s) (slow : s ≤ d) : freq^s ≤ Real.exp (d*G) := by
    rw [Real.rpow_def_of_pos (zero_lt_two.trans_le hf)]
    exact Real.exp_le_exp.mpr (calc
      Real.log freq*s ≤ G*s := mul_le_mul_of_nonneg_right hlog hs
      _ ≤ d*G := by rw [mul_comm G s]; exact mul_le_mul_of_nonneg_right slow g0)
  have einf : Real.exp (d*G) ≤ Y := le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith only [h6])
  have yf : freq ≤ Y := by
    rw [← Real.rpow_one freq]
    exact (hz 1 zero_le_one (by dsimp only [d]; linarith only [r0,hRm])).trans einf
  have hμi : μ⁻¹ = freq^Rm := by rw [hμ,Real.rpow_neg (by linarith only [hf]),inv_inv]
  have inverse : μ⁻¹ ≤ Real.exp (d*G) :=
    hμi ▸ hz Rm hRm (by dsimp only [d]; linarith only [r0])
  have yT : T ≤ Y := calc
    _ ≤ 6*μ⁻¹ := hTmax.trans_eq (div_eq_mul_inv _ _)
    _ ≤ 6*Real.exp (d*G) := mul_le_mul_of_nonneg_left inverse (by norm_num)
    _ ≤ (6+fixed)*Real.exp (d*G) := mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg _)
  have yR : R ≤ Y :=
    (hRmax.trans (hz r r0 (by dsimp only [d]; linarith only [hRm]))).trans einf
  have ys (s : ℝ) (hs : s ≤ d) : Real.exp (s*G) ≤ Y :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs g0)).trans einf
  have ys2 := ys 2 (by dsimp only [d]; linarith only [r0,hRm])
  have ysize := hsize'.trans ys2
  have jet : Cjet*(freq^6*size) ≤ Y^8 := calc
    _ ≤ Y*(Y^6*Y) := mul_le_mul (hjet'.trans yfixed)
      (mul_le_mul (pow_le_pow_left₀ (by linarith only [hf]) yf 6) ysize hsize (by positivity))
      (by positivity) y0
    _ = _ := by ring
  have yK : K ≤ Y^9 := calc
    _ ≤ Y^8+1 := add_le_add jet hM'
    _ ≤ 2*Y^8 := by linarith only [one_le_pow₀ y1 (n := 8)]
    _ ≤ _ := by
      rw [pow_succ Y 8,mul_comm (Y^8) Y]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 6).trans y6) (pow_nonneg y0 _)
  have yF : F ≤ Y^2 :=
    hF'.trans (pow_le_pow_left₀ (by linarith only [hf]) yf 2)
  have yB : Bflow ≤ Y^17 := calc
    _ ≤ T*(Cjet*(freq^6*size))*F^4 := hBflow'
    _ ≤ (Y*Y^8)*(Y^2)^4 := mul_le_mul (mul_le_mul yT jet (by positivity) y0)
      (pow_le_pow_left₀ hF yF 4) (by positivity) (by positivity)
    _ = _ := by ring
  have ly : Real.log Y ≤ (Real.log (6+fixed)+d)*G := by
    have hp : 0 < 6+fixed := (by norm_num : (0:ℝ) < 6).trans_le h6
    dsimp only [Y]
    rw [Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp]
    have log0 : 0 ≤ Real.log (6+fixed) := Real.log_nonneg (by linarith only [h6])
    calc
      _ ≤ Real.log (6+fixed)*G+d*G := add_le_add (le_mul_of_one_le_right log0 hG) le_rfl
      _ = _ := by ring
  have lp : Real.log P ≤ Bphys*G := by
    dsimp only [P,Bphys]
    rw [Real.log_pow]
    calc
      _ ≤ 18*((Real.log (6+fixed)+d)*G) := mul_le_mul_of_nonneg_left ly (by norm_num)
      _ = _ := by dsimp only [d,r]; ring
  refine ⟨P,((by norm_num : (2:ℝ) ≤ 6).trans y6).trans yP,yfixed.trans yP,yf.trans yP,
    lp,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← Real.exp_log (zero_lt_one.trans_le (y1.trans yP))]
    exact Real.exp_le_exp.mpr lp
  · exact (seed_base_norm_add_trial_radius_le hG hγ hsize').trans
      ((ys 3 (by dsimp only [d,r]; linarith only [hRm])).trans yP)
  · exact max_le (inverse.trans (einf.trans yP)) (max_le (yT.trans yP)
      (max_le (yK.trans (powY 9 (by decide))) (max_le (yF.trans (powY 2 (by decide)))
        (max_le (yB.trans (powY 17 (by decide))) (max_le (yR.trans yP) ((hW'.trans yfixed).trans yP))))))
  · calc
      _ ≤ Y^2*Y := mul_le_mul yF (hE.trans yfixed) (Real.exp_nonneg _) (sq_nonneg _)
      _ = Y^3 := by ring
      _ ≤ P := powY 3 (by decide)
  · have : (7:ℝ) ≤ Y^2 := by nlinarith only [y6,sq_nonneg (Y-6)]
    exact this.trans (powY 2 (by decide))
  · have invt : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
    have : 1+T+T⁻¹ ≤ Y^2 := by nlinarith only [yT,invt,y6,sq_nonneg (Y-6)]
    exact this.trans (powY 2 (by decide))
  · intro δ hδ' H A
    have K0 : 0 ≤ K := by dsimp only [K]; positivity
    have form : H+1 = 10+14*K := by dsimp only [H]; ring
    have boundA : A ≤ 10+15*K := by
      dsimp only [A]
      rw [form]
      have term := mul_le_of_le_one_right (show 0 ≤ 10+14*K by positivity) hδ'
      linarith only [term]
    calc
      _ = 9*A := by ring
      _ ≤ 225*Y^9 := by nlinarith only [boundA,yK,one_le_pow₀ y1 (n := 9)]
      _ ≤ Y^13 := by
        have large : (225:ℝ) ≤ Y^4 := (by norm_num : (225:ℝ) ≤ 6^4).trans
          (pow_le_pow_left₀ (by norm_num) y6 _)
        exact (mul_le_mul_of_nonneg_right large (pow_nonneg y0 9)).trans_eq (by ring)
      _ ≤ P := powY 13 (by decide)

end ChaplyginBlowup.Seed
