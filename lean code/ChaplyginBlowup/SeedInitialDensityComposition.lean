import ChaplyginBlowup.ProfilePhaseTraceL2
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The initial density is the reciprocal of the sound speed.  The
composition retains the small (L^2) norm of the sound speed perturbation
at every fixed order before taking the initial phase trace. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

private theorem initialReciprocal_uniform_jets (m : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ A : ℝ, 0 < A ∧ ∀ {q : Space × ℝ → ℝ}, ContDiff ℝ ∞ q →
      (∀ x, |q x| ≤ 1/2) →
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k q x‖ ≤ L) →
      ContDiff ℝ ∞ (fun x => (1+q x)⁻¹) ∧
        ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fun y => (1+q y)⁻¹) x‖ ≤ A := by
  let U : Set ℝ := Ioi (-1)
  let K : Set ℝ := Icc (-(1/2:ℝ)) (1/2)
  let g (a : ℝ) := (1+a)⁻¹
  have hU : IsOpen U := isOpen_Ioi
  have hK : K ⊆ U := fun x hx => lt_of_lt_of_le (by norm_num) hx.1
  have hg : ContDiffOn ℝ ∞ g U := by
    apply (contDiffOn_const.add contDiffOn_id).inv
    intro a ha
    change -1 < a at ha
    exact (by linarith : 0 < 1+a).ne'
  have hOrd (k : ℕ) : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have hCont (k : ℕ) : ContinuousOn (fun a => ‖iteratedFDeriv ℝ k g a‖) K := by
    have he (a : ℝ) (ha : a ∈ U) :
        iteratedFDerivWithin ℝ k g U a = iteratedFDeriv ℝ k g a :=
      iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        ((hg.contDiffAt (hU.mem_nhds ha)).of_le (hOrd k)) ha
    refine ((hg.continuousOn_iteratedFDerivWithin (hOrd k) hU.uniqueDiffOn).norm.congr ?_).mono hK
    exact fun a ha => congrArg norm (he a ha).symm
  choose D hD using fun k => isCompact_Icc.bddAbove_image (hCont k)
  let C := 1 + ∑ k ∈ range (m+1), |D k|
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let A := (m.factorial : ℝ)*C*L^m
  have hA : 0 < A := mul_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hC)
    (pow_pos (zero_lt_one.trans_le hL) _)
  have hOuter (x : ℝ) (hx : x ∈ K) (j : ℕ) (hj : j ≤ m) : ‖iteratedFDerivWithin ℝ j g U x‖ ≤ C := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hg.contDiffAt (hU.mem_nhds (hK hx))).of_le (hOrd j)) (hK hx)]
    have hbound := hD j (mem_image_of_mem (fun a => ‖iteratedFDeriv ℝ j g a‖) hx)
    have hSum : |D j| ≤ ∑ k ∈ range (m+1), |D k| :=
      single_le_sum (fun k _ => abs_nonneg (D k)) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (hbound.trans ((le_abs_self _).trans hSum)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨A,hA,?_⟩
  intro q hq hsmall hjet
  have hRange (x : Space × ℝ) : q x ∈ K := abs_le.mp (hsmall x)
  have hMaps : MapsTo q univ U := fun x _ => hK (hRange x)
  have hAll : range q ⊆ U := by
    rintro z ⟨x,hx⟩
    rw [← hx]
    exact hK (hRange x)
  refine ⟨contDiffOn_univ.mp (hg.comp hq.contDiffOn hMaps),?_⟩
  intro k hk x
  change ‖iteratedFDeriv ℝ k (g ∘ q) x‖ ≤ A
  have hD' (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) : ‖iteratedFDeriv ℝ i q x‖ ≤ L^i := by
    exact (hjet i (hik.trans hk) x).trans (le_self_pow₀ hL (by omega))
  have hp : ‖iteratedFDeriv ℝ k (g ∘ q) x‖ ≤ (k.factorial : ℝ)*C*L^k :=
    norm_iteratedFDeriv_comp_le' hAll hU.uniqueDiffOn hg hq (hOrd k) x
      (fun j hj => hOuter (q x) (hRange x) j (hj.trans hk)) hD'
  refine hp.trans (mul_le_mul ?_ (pow_le_pow_right₀ hL hk)
    (pow_nonneg (zero_le_one.trans hL) _)
    (mul_nonneg (Nat.cast_nonneg _) hC.le))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hC.le

/-- At fixed order on the product domain, the reciprocal perturbation
keeps a factor of the original (L^2) size. No support-volume term enters. -/
theorem exists_initialDensity_jet_l2_bound (m : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : Space × ℝ → ℝ} {B : ℝ}
      (ν : Measure (Space × ℝ)), 0 ≤ B → ContDiff ℝ ∞ q →
      (∀ x, |q x| ≤ 1/2) →
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k q x‖ ≤ L) →
      (∀ k ≤ m, eLpNorm (iteratedFDeriv ℝ k q) 2 ν ≤ ENNReal.ofReal B) →
      ContDiff ℝ ∞ (fun x => (1+q x)⁻¹-1) ∧
      ∀ k ≤ m, eLpNorm (iteratedFDeriv ℝ k (fun x => (1+q x)⁻¹-1)) 2 ν ≤
        ENNReal.ofReal (C*B) := by
  obtain ⟨A,hA,hG⟩ := initialReciprocal_uniform_jets m hL
  let C := (2:ℝ)^m*A
  have hC : 0 < C := mul_pos (pow_pos (by norm_num) _) hA
  refine ⟨C,hC,?_⟩
  intro q B ν hB hq hSmall hqInf hqL2
  let g (x : Space × ℝ) := (1+q x)⁻¹
  obtain ⟨hg,hgInf⟩ := hG hq hSmall hqInf
  have hEq : (fun x => (1+q x)⁻¹-1) = fun x => q x*(-g x) := by
    funext x
    have hpos : 0 < 1+q x := by linarith [(abs_le.mp (hSmall x)).1]
    dsimp only [g]
    field_simp [hpos.ne']
    <;> ring
  rw [hEq]
  refine ⟨hq.mul hg.neg,?_⟩
  intro k hk
  let P (i : ℕ) (x : Space × ℝ) := ‖iteratedFDeriv ℝ i q x‖
  let a (i : ℕ) : ℝ := (k.choose i : ℝ)*A
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (Nat.cast_nonneg _) hA.le
  have hP (i : ℕ) (hi : i ∈ range (k+1)) : Continuous (P i) := by
    have h' : (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl i
    exact (hq.continuous_iteratedFDeriv h').norm
  have hPoint (x : Space × ℝ) : ‖iteratedFDeriv ℝ k (fun x => q x*(-g x)) x‖ ≤
      ‖(∑ i ∈ range (k+1), a i • P i) x‖ := by
    have h' : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
    refine (norm_iteratedFDeriv_mul_le hq hg.neg x h').trans ?_
    rw [Real.norm_of_nonneg]
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      refine sum_le_sum fun i _ => ?_
      have ht := hgInf (k-i) ((Nat.sub_le _ _).trans hk) x
      change (k.choose i:ℝ)*P i x*‖iteratedFDeriv ℝ (k-i) (-g) x‖ ≤ _
      rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
      calc
        _ ≤ (k.choose i:ℝ)*P i x*A :=
          mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        _ = _ := by dsimp only [a]; ring
    · rw [Finset.sum_apply]
      exact sum_nonneg fun i _ => mul_nonneg (ha i) (norm_nonneg _)
  have hSum : (∑ i ∈ range (k+1), a i) = (2:ℝ)^k*A := by
    dsimp only [a]
    rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  have hE (i : ℕ) (hi : i ∈ range (k+1)) :
      eLpNorm (a i • P i) 2 ν ≤ ENNReal.ofReal (a i*B) := by
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (ha i),ENNReal.ofReal_mul (ha i)]
    have hN : eLpNorm (P i) 2 ν ≤ ENNReal.ofReal B := by
      dsimp only [P]
      rw [eLpNorm_norm]
      exact hqL2 i ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hk)
    exact mul_le_mul' le_rfl hN
  calc
    _ ≤ eLpNorm (∑ i ∈ range (k+1), a i • P i) 2 ν :=
      eLpNorm_mono_ae (Filter.Eventually.of_forall hPoint)
    _ ≤ ∑ i ∈ range (k+1), eLpNorm (a i • P i) 2 ν :=
      eLpNorm_sum_le (fun i hi => ((hP i hi).const_smul (a i)).aestronglyMeasurable) (by norm_num)
    _ ≤ ∑ i ∈ range (k+1), ENNReal.ofReal (a i*B) := sum_le_sum hE
    _ = ENNReal.ofReal (((2:ℝ)^k*A)*B) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ha i) hB),← Finset.sum_mul,hSum]
    _ ≤ ENNReal.ofReal (C*B) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) hA.le) hB)

end ChaplyginBlowup.Seed
