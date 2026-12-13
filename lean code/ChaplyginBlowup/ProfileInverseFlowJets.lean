import ChaplyginBlowup.TransverseFrameLabelLift

/-! The true inverse particle map leaves the angular coordinate unchanged.
That coordinate contributes only its first derivative. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight

set_option maxHeartbeats 8500000 in
theorem inverseFlowAngleLift_iteratedFDeriv_le_weight
    (Y : Space → Space) (hY : ContDiff ℝ ∞ Y) {A R D : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hJet : ∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n Y x‖ ≤ D*weight n A R) :
    ContDiff ℝ ∞ (Prod.map Y (id : ℝ → ℝ)) ∧ ∀ n > 0, ∀ z,
      ‖iteratedFDeriv ℝ n (Prod.map Y (id : ℝ → ℝ)) z‖ ≤ (D+1)*weight n A R := by
  let Y₀ (z : Space × ℝ) := Y z.1
  let L := snd ℝ Space ℝ
  have hY₀ : ContDiff ℝ ∞ Y₀ := hY.comp contDiff_fst
  have hL : ContDiff ℝ ∞ L := L.contDiff
  change ContDiff ℝ ∞ (fun z => (Y₀ z,L z)) ∧ _
  refine ⟨hY₀.prodMk hL,fun n hn z => ?_⟩
  have hPos : 0 ≤ weight n A R := by unfold weight; positivity
  have hOne : 1 ≤ weight n A R := by
    unfold weight
    have hPow : 1 ≤ R^n := one_le_pow₀ hR
    have hFac : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hFac₂ : 1 ≤ (n.factorial:ℝ)^2 := one_le_pow₀ hFac
    have hExp : 1 ≤ Real.exp (A*(n:ℝ)^16) := Real.one_le_exp (by positivity)
    calc
      (1:ℝ) = 1*1*1 := by norm_num
      _ ≤ _ := by gcongr
  have hYBound : ‖iteratedFDeriv ℝ n Y₀ z‖ ≤ D*weight n A R := by
    have hLift := (norm_iteratedFDerivWithin_labelAngleLift_le isOpen_univ Y hY.contDiffOn).2 z (mem_univ _) n
    have hLift' : ‖iteratedFDeriv ℝ n Y₀ z‖ ≤ ‖iteratedFDeriv ℝ n Y z.1‖ := by
      simpa only [preimage_univ,iteratedFDerivWithin_univ] using hLift
    exact hLift'.trans (hJet n hn z.1)
  have hLBound : ‖iteratedFDeriv ℝ n L z‖ ≤ 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (L : Space × ℝ → ℝ) = fun _ => L by
      funext p; exact L.fderiv]
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact L.opNorm_le_bound zero_le_one fun p => by rw [one_mul]; exact norm_snd_le p
    | succ m =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m),Pi.zero_apply,norm_zero,zero_le_one]
  change ‖iteratedFDeriv ℝ n (fun z => (Y₀ z,L z)) z‖ ≤ _
  have hn' : (n:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  rw [iteratedFDeriv_prodMk hY₀.contDiffAt hL.contDiffAt hn']
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (by positivity) hPos)
  intro v
  change max ‖iteratedFDeriv ℝ n Y₀ z v‖ ‖iteratedFDeriv ℝ n L z v‖ ≤ _
  have hv : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hComp₁ : D*weight n A R ≤ (D+1)*weight n A R := mul_le_mul_of_nonneg_right (by linarith) hPos
  have hComp₂ : 1 ≤ (D+1)*weight n A R := hOne.trans (le_mul_of_one_le_left hPos (by linarith))
  exact max_le ((ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hYBound.trans hComp₁) hv))
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hLBound.trans hComp₂) hv))

end ChaplyginBlowup.Ray
