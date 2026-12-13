import ChaplyginBlowup.SeedWeightedSpatialTensorSup
import ChaplyginBlowup.DerivativeWeight

/-! The final embedding in eq:physical-flow-class. Two additional
spatial orders of one field pay for its weighted pointwise derivatives.
The same new constants serve every time slice and every spatial order. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

private theorem seed_order_weight_le {A K : ℝ} (hA : 0 ≤ A) (hK : 1 ≤ K) {m n : ℕ}
    (order : m ≤ n) : weight m A K ≤ weight n A K := by
  have fac : (m.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le order
  have hz : (m:ℝ) ≤ n := by exact_mod_cast order
  unfold weight
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ hK order)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) fac _) (sq_nonneg _) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hz _) hA))
    (Real.exp_pos _).le (by positivity)

set_option maxHeartbeats 6100000 in
theorem exists_closed_slices_weighted_pointwise_class {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R H K A : ℝ}, 0 ≤ a → a ≤ 3/2 → 1 ≤ R →
      1 ≤ H → 1 ≤ K → 0 ≤ A →
      ∀ F : Icc (0:ℝ) T → Space → E, (∀ t, ContDiff ℝ ∞ (F t)) →
      let ν := densityMeasure fun x => conjugatingWeight a R x^2
      (∀ t m, let G := iteratedFDeriv ℝ m (F t)
        MemLp G 2 ν ∧ lpNorm G 2 ν ≤ H*weight m A K) →
      ∃ M : ℝ, 1 ≤ M ∧ Real.log M+Real.log K+(A+(1+A)) ≤ C*(1+Real.log H+Real.log K+A) ∧
        ∀ t m, let G := iteratedFDeriv ℝ m (F t)
          let cap := M*weight m (A+(1+A)) K
          MemLp G 2 ν ∧ lpNorm G 2 ν ≤ cap ∧ ∀ x, conjugatingWeight a R x*‖G x‖ ≤ cap := by
  obtain ⟨c,cp,embed⟩ := exists_weighted_spatial_tensor_sup (E := E)
  obtain ⟨d,dp,shift⟩ := lemma_3_4
  let k := d*(3:ℝ)^16
  have k₀ : 0 ≤ k := by dsimp only [k]; positivity
  refine ⟨c+4+k,by linarith only [cp,k₀],?_⟩
  intro T a R H K A ha hu hR hH hK hA F sm ν data
  let G := 1+Real.log H+Real.log K+A
  let M := (1+c)*H*K^2*Real.exp (k*(1+A))
  have hp := zero_lt_one.trans_le hH
  have kp := zero_lt_one.trans_le hK
  have ep := Real.exp_pos (k*(1+A))
  have big : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right cp.le) hH) (one_le_pow₀ hK))
    (Real.one_le_exp (mul_nonneg k₀ (by positivity)))
  have haveG : 1 ≤ G := by dsimp only [G]; linarith only [Real.log_nonneg hH,Real.log_nonneg hK,hA]
  have aG : 1+A ≤ G := by dsimp only [G]; linarith only [Real.log_nonneg hH,Real.log_nonneg hK]
  have logOne : Real.log (1+c) ≤ c :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have lg : Real.log M+Real.log K+(A+(1+A)) ≤ (c+4+k)*G := by
    rw [show M = (1+c)*H*K^2*Real.exp (k*(1+A)) from rfl,
      Real.log_mul (mul_pos (mul_pos (by positivity) hp) (pow_pos kp 2)).ne' ep.ne',
      Real.log_mul (mul_pos (by positivity) hp).ne' (pow_pos kp 2).ne',
      Real.log_mul (by positivity : 0 < 1+c).ne' hp.ne',Real.log_pow,Real.log_exp]
    have budget : Real.log H+3*Real.log K+(A+(1+A)) ≤ 4*G := by
      dsimp only [G]
      linarith only [Real.log_nonneg hH,Real.log_nonneg hK,hA]
    have expense := mul_le_mul_of_nonneg_left aG k₀
    have fixed := le_mul_of_one_le_right cp.le haveG
    norm_num only [Nat.cast_ofNat]
    linarith only [logOne,budget,expense,fixed]
  refine ⟨M,big,lg,?_⟩
  intro t m Z cap
  let W := H*weight (m+2) A K
  have w₀ : 0 ≤ W := by dsimp only [W,weight]; positivity
  have bounds (j : ℕ) (hj : j ≤ 2) :
      MemLp (iteratedFDeriv ℝ (m+j) (F t)) 2 ν ∧
      lpNorm (iteratedFDeriv ℝ (m+j) (F t)) 2 ν ≤ W :=
    ⟨(data t (m+j)).1,(data t (m+j)).2.trans
      (mul_le_mul_of_nonneg_left (seed_order_weight_le hA hK (Nat.add_le_add_left hj m)) hp.le)⟩
  have translate : W ≤ (H*K^2*Real.exp (k*(1+A)))*weight m (A+(1+A)) K := by
    have loss : k*(1+A) = d*(1+A)*(3:ℝ)^16 := by dsimp only [k]; ring
    dsimp only [W]
    rw [loss]
    have h := (shift m 2 A 0 K 1 hA le_rfl hK zero_lt_one le_rfl).1
    simp only [zero_mul,Real.exp_zero,one_mul,add_zero,inv_one,one_pow,Nat.cast_ofNat,mul_one,
      show (1:ℝ)+2=3 by norm_num] at h
    exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by ring)
  have cost : (1+c)*W ≤ cap := by
    dsimp only [cap,M]
    exact (mul_le_mul_of_nonneg_left translate (by positivity)).trans_eq (by ring)
  have point := embed ha hu hR w₀ (sm t) m bounds
  have size := (bounds 0 (by omega)).2
  simp only [Nat.add_zero] at size
  refine ⟨(data t m).1,size.trans ((le_mul_of_one_le_left w₀ (le_add_of_nonneg_right cp.le)).trans cost),?_⟩
  intro x
  exact (point x).trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) w₀).trans cost)

end ChaplyginBlowup.Seed
