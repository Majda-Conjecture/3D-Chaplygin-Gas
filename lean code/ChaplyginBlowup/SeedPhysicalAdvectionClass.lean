import ChaplyginBlowup.SeedWeightedVelocitySpatialJets
import ChaplyginBlowup.DerivativeWeightLpProduct

/-! The transport term in the second particle time derivative in
`eq:flow-time-chain`. The undifferentiated velocity carries the spatial
weight in Leibniz's formula. The single derivative on its Jacobian is
paid by the fixed shift in Lemma 3.4. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem physical_advection_class :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R B : ℝ} {f : Flow}, 0 ≤ a →
    WeightedSeedStateClass f T a R B →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    ∃ H K A : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ C*(1+B) ∧
      ∀ (t : Icc (0:ℝ) T) m,
        let Y := iteratedFDeriv ℝ m (fun x => fderiv ℝ (f.v t) x (f.v t x))
        MemLp Y 2 ν ∧ lpNorm Y 2 ν ≤ H*weight m A K ∧
          ∀ x, conjugatingWeight a R x*‖Y x‖ ≤ H*weight m A K := by
  obtain ⟨c,cp,shift⟩ := lemma_3_4
  let d := c*(2:ℝ)^16
  have dp : 0 ≤ d := by dsimp only [d]; positivity
  refine ⟨8+d,by linarith only [dp],?_⟩
  intro T a R B f ha state sm ν
  obtain ⟨H,K,A,hH,hK,hA,price,original⟩ := state.velocity_spatial_jets sm
  have hp := zero_lt_one.trans_le hH
  have kp := zero_lt_one.trans_le hK
  have lh := Real.log_nonneg hH
  have lk := Real.log_nonneg hK
  have bp : 0 ≤ B := by linarith only [price,lh,lk,hA]
  let E := A+(1+A)
  let F := H*K*Real.exp (d*(1+A))
  let cap := 3*F*H
  have ep : 0 ≤ E := by dsimp only [E]; positivity
  have oneF : 1 ≤ F := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hH hK) (Real.one_le_exp (mul_nonneg dp (by linarith only [hA])))
  have fp := zero_lt_one.trans_le oneF
  have oneCap : 1 ≤ cap := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) oneF) hH
  have logcap : Real.log cap+Real.log K+E ≤ (8+d)*(1+B) := by
    have three : Real.log (3:ℝ) ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))).trans_eq (by norm_num)
    dsimp only [cap,E]
    rw [Real.log_mul (mul_pos (by norm_num) fp).ne' hp.ne',Real.log_mul (by norm_num : (3:ℝ) ≠ 0) fp.ne']
    rw [show Real.log F = Real.log H+Real.log K+d*(1+A) by
      dsimp only [F]
      rw [Real.log_mul (mul_pos hp kp).ne' (Real.exp_pos _).ne',Real.log_mul hp.ne' kp.ne',Real.log_exp]]
    nlinarith only [price,three,bp,hA,lh,lk,mul_le_mul_of_nonneg_left (show A ≤ B by linarith only [price,lh,lk]) dp]
  refine ⟨cap,K,E,oneCap,hK,ep,logcap,?_⟩
  have grow (m : ℕ) : weight m A K ≤ weight m E K := by
    unfold weight
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ 1+A by linarith only [hA])) (by positivity))) (by positivity)
  have shifted (m : ℕ) : H*weight (m+1) A K ≤ F*weight m E K := by
    have raw := (shift m 1 A 0 K 1 hA le_rfl hK zero_lt_one le_rfl).1
    have shiftOne : weight (m+1) A K ≤ (K*Real.exp (d*(1+A)))*weight m E K := by
      simpa only [E,d,Nat.cast_one,zero_mul,Real.exp_zero,one_mul,pow_one,add_zero,
        one_div,inv_one,one_pow,mul_one,one_add_one_eq_two,mul_right_comm,mul_assoc] using raw
    exact (mul_le_mul_of_nonneg_left shiftOne hp.le).trans_eq (by dsimp only [F]; ring)
  intro t m Y
  let v := f.v t
  let J := fderiv ℝ v
  let act := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
  have sv : ContDiff ℝ ∞ v := sm.fst.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x : Space => ⟨t.property,mem_univ x⟩)
  have sJ : ContDiff ℝ ∞ J := sv.fderiv_right (m := ∞) (by simp)
  have data (j : ℕ) :
      MemLp (iteratedFDeriv ℝ j v) 2 ν ∧ lpNorm (iteratedFDeriv ℝ j v) 2 ν ≤ H*weight j A K ∧
      ∀ x, conjugatingWeight a R x * ‖iteratedFDeriv ℝ j v x‖ ≤ H*weight j A K := by
    simpa only [weight,mul_assoc] using original j t
  have unif (j : ℕ) (x : Space) (_ : x ∈ (univ : Set Space)) :
      ‖iteratedFDerivWithin ℝ j J univ x‖ ≤ F*weight j E K := by
    have χ : 1 ≤ conjugatingWeight a R x := Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    rw [iteratedFDerivWithin_univ]
    change ‖iteratedFDeriv ℝ j (fderiv ℝ v) x‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv]
    exact ((le_mul_of_one_le_left (norm_nonneg _) χ).trans ((data _).2.2 x)).trans (shifted j)
  have mG (j : ℕ) : AEStronglyMeasurable (fun x : Space => (1:ℝ) • iteratedFDerivWithin ℝ j v univ x) ν := by
    simpa only [one_smul,iteratedFDerivWithin_univ] using (data j).1.1
  have hG (j : ℕ) : eLpNorm (fun x : Space => (1:ℝ) • iteratedFDerivWithin ℝ j v univ x) 2 ν ≤
      ENNReal.ofReal (H*weight j E K) := by
    simp only [one_smul,iteratedFDerivWithin_univ,← ofReal_lpNorm (data j).1]
    exact ENNReal.ofReal_le_ofReal ((data j).2.1.trans (mul_le_mul_of_nonneg_left (grow j) hp.le))
  have aw : 0 ≤ weight m E K := by unfold weight; positivity
  have actN : ‖act‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have raw := eLpNorm_iteratedFDerivWithin_bilinear_le_weight act uniqueDiffOn_univ sJ.contDiffOn sv.contDiffOn
    ν (Eventually.of_forall fun x => mem_univ x) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (fun _ => 1) ep kp.le kp.le fp.le hp.le unif mG hG m
  have normB : 3*‖act‖*F*H*weight m E K ≤ cap*weight m E K := by
    calc
      _ ≤ 3*(1:ℝ)*F*H*weight m E K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left actN (by norm_num)) fp.le) hp.le) aw
      _ = _ := by simp only [mul_one,cap]
  have leE : eLpNorm Y 2 ν ≤ ENNReal.ofReal (cap*weight m E K) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal normB)
    simpa only [one_smul,iteratedFDerivWithin_univ,max_self,act,id_apply] using raw
  have meas : AEStronglyMeasurable Y ν :=
    (contDiff_infty.mp (sJ.clm_apply sv) m).continuous_iteratedFDeriv'.aestronglyMeasurable
  refine ⟨⟨meas,leE.trans_lt ENNReal.ofReal_lt_top⟩,?_,?_⟩
  · rw [← toReal_eLpNorm meas]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (zero_le_one.trans oneCap) aw) leE
  · intro x
    let χ := conjugatingWeight a R x
    have positive : 0 < χ := conjugatingWeight_pos a R x
    have pt (j : ℕ) : ‖iteratedFDerivWithin ℝ j v univ x‖ ≤ (H/χ)*weight j E K := by
      rw [iteratedFDerivWithin_univ,div_mul_eq_mul_div,le_div_iff₀ positive,mul_comm _ χ]
      exact ((data j).2.2 x).trans (mul_le_mul_of_nonneg_left (grow j) hp.le)
    have h := norm_iteratedFDerivWithin_bilinear_le_weight act actN (mem_univ x) uniqueDiffOn_univ
      sJ.contDiffOn sv.contDiffOn ep kp.le kp.le fp.le (div_nonneg hp.le positive.le)
      (fun j => unif j x (mem_univ x)) pt m
    have pay : ‖Y x‖ ≤ 3*F*(H/χ)*weight m E K := by
      simpa only [act,id_apply,iteratedFDerivWithin_univ,max_self] using h
    exact (mul_le_mul_of_nonneg_left pay positive.le).trans_eq (by
      change χ*(3*F*(H/χ)*weight m E K) = cap*weight m E K
      dsimp only [cap]
      field_simp <;> ring)
end ChaplyginBlowup.Seed
