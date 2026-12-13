import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.DerivativeWeightComposition
import ChaplyginBlowup.SeedWeightPowerDerivatives

/-! The actual radial multiplier has uniform Gevrey bounds over its
support ball, with a factor of R⁻¹ for every spatial derivative. -/

noncomputable section

open Set ContinuousLinearMap ChaplyginBlowup.DerivativeWeight
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

private theorem norm_iteratedFDeriv_unitQuadratic {x : Space} (hx : ‖x‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    ‖iteratedFDeriv ℝ n (fun y : Space => 1+‖y‖^2) x‖ ≤ 2*weight n 0 1 := by
  let q (y : Space) := 1+‖y‖^2
  let L : Space →L[ℝ] (Space →L[ℝ] ℝ) := (2:ℝ) • innerSL ℝ
  have hq : fderiv ℝ q = L := by
    funext y
    change fderiv ℝ (fun u : Space => 1+‖u‖^2) y = L y
    simp only [fderiv_const_add,fderiv_norm_sq_apply,L,smul_apply,two_smul]
  have hL : ‖L‖ ≤ 2 := by
    apply opNorm_le_bound _ (by norm_num)
    intro y
    have hi : ‖innerSL ℝ y‖ ≤ ‖y‖ := by
      apply opNorm_le_bound _ (norm_nonneg _)
      intro z
      rw [innerSL_apply_apply,Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    simp only [L,smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hi (by norm_num)
  have hLD : fderiv ℝ (fun x => L x) = fun _ => L := funext (fun _ => L.fderiv)
  change ‖iteratedFDeriv ℝ n q x‖ ≤ 2*weight n 0 1
  rcases n with _ | _ | _ | n
  · omega
  · rw [norm_iteratedFDeriv_one,hq]
    norm_num [weight]
    exact (L.le_opNorm x).trans ((mul_le_mul hL hx (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
  · rw [← norm_iteratedFDeriv_fderiv (n := 1),hq,norm_iteratedFDeriv_one,L.fderiv]
    exact hL.trans (by norm_num [weight])
  · rw [← norm_iteratedFDeriv_fderiv (n := n+2),hq,← norm_iteratedFDeriv_fderiv (n := n+1),hLD,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),Pi.zero_apply,norm_zero]
    unfold weight
    positivity

set_option maxHeartbeats 6500000 in
theorem conjugatingWeight_gevreyTwo_on_support {a R : ℝ} (ha : a/2 ∈ Icc (0:ℝ) 1)
    (hR : 0 < R) (x : Space) (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (conjugatingWeight a R) x‖ ≤ 2*weight n 0 (4/R) := by
  let q (y : Space) := 1+‖y‖^2
  let g (u : ℝ) := u^(a/2)
  let S := Ioi (0:ℝ)
  have hq (y : Space) : 0 < q y := by dsimp only [q]; positivity
  have hs : MapsTo q (univ : Set Space) S := fun y _ => hq y
  have hqC : ContDiff ℝ ∞ q := contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hgC : ContDiffOn ℝ ∞ g S :=
    (contDiffOn_id (𝕜 := ℝ) (s := S)).rpow_const_of_ne (fun x hx => (show (0:ℝ) < x from hx).ne')
  have hUnit (y : Space) (hy : ‖y‖ ≤ 1) :
      ‖iteratedFDeriv ℝ n (conjugatingWeight a 1) y‖ ≤ 2*weight n 0 4 := by
    have hqy : q y ∈ Icc (1:ℝ) 2 := by
      change 1 ≤ 1+‖y‖^2 ∧ 1+‖y‖^2 ≤ 2
      have hSq := pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [one_pow] at hSq
      exact ⟨le_add_of_nonneg_right (sq_nonneg _),by linarith only [hSq]⟩
    have hgBound (m : ℕ) : ‖iteratedFDerivWithin ℝ m g S (q y)‖ ≤ 2*weight m 0 1 := by
      rw [iteratedFDerivWithin_of_isOpen m isOpen_Ioi (hq y)]
      have hFac : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.succ_le_iff.mpr (Nat.factorial_pos m)
      have hh : (m.factorial:ℝ) ≤ (m.factorial:ℝ)^2 := by rw [pow_two]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hFac
      simpa only [weight,one_pow,one_mul,zero_mul,Real.exp_zero,mul_one] using
        (norm_iteratedFDeriv_rpow_on_Icc_one_two ha hqy m).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    have hComp := norm_iteratedFDerivWithin_comp_le_weight (mem_univ y) uniqueDiffOn_univ (uniqueDiffOn_Ioi 0)
      hs hqC.contDiffOn hgC (A := 0) (C := 2) (D := 2) (R := 1) (S := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgBound
      (fun k hk => by simpa only [iteratedFDerivWithin_univ,q] using norm_iteratedFDeriv_unitQuadratic hy k hk) n
    have he : g ∘ q = conjugatingWeight a 1 := by
      funext u
      simp only [g,q,Function.comp_apply,conjugatingWeight,one_pow,div_one]
    rw [he,iteratedFDerivWithin_univ] at hComp
    norm_num at hComp
    exact hComp
  have he : conjugatingWeight a R = fun y => conjugatingWeight a 1 (R⁻¹ • y) := by
    funext y
    simp only [conjugatingWeight,one_pow,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le),mul_pow,inv_pow,div_eq_mul_inv,inv_one,mul_one]
    rw [mul_comm ((R^2)⁻¹) (‖y‖^2)]
  have hx₀ : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  rw [he,iteratedFDeriv_comp_const_smul _ ((conjugatingWeight_contDiff a 1).of_le (WithTop.coe_le_coe.mpr (show (n : ENat) ≤ ⊤ from le_top))),
    norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) n)]
  refine (mul_le_mul_of_nonneg_left (hUnit _ hx₀) (pow_nonneg (inv_nonneg.mpr hR.le) n)).trans_eq ?_
  simp only [weight,div_eq_mul_inv,mul_pow]
  ring

end ChaplyginBlowup.Seed
