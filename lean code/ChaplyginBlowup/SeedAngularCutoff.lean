import ChaplyginBlowup.SeedCutoffRatio

/-! The angular bump of the pinned supplement, separating its exact
formula from the bounds used in the periodic profile construction. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed

def seedAngularBump (z : ℝ) : ℝ := Real.exp 1*expNegInvGlue (1-4*z^2)

theorem seedAngularBump_even (z : ℝ) : seedAngularBump (-z) = seedAngularBump z := by
  simp only [seedAngularBump,neg_sq]

theorem seedAngularBump_zero : seedAngularBump 0 = 1 := by
  simp only [seedAngularBump,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero]
  have h : expNegInvGlue 1 = Real.exp (-1) := by norm_num [expNegInvGlue]
  rw [h,← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem seedAngularBump_eq_zero_of_half_le_abs (z : ℝ) (hz : (1/2:ℝ) ≤ |z|) : seedAngularBump z = 0 := by
  have h : (1/2:ℝ)^2 ≤ |z|^2 := pow_le_pow_left₀ (by norm_num) hz 2
  rw [sq_abs] at h
  rw [seedAngularBump,expNegInvGlue.zero_of_nonpos (by linarith only [h]),mul_zero]

theorem seedAngularBump_range (z : ℝ) : seedAngularBump z ∈ Icc (0:ℝ) 1 := by
  have h : expNegInvGlue (1-4*z^2) ≤ expNegInvGlue 1 :=
    expNegInvGlue.monotone (by nlinarith only [sq_nonneg z])
  refine ⟨mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _),?_⟩
  simpa only [seedAngularBump,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,seedAngularBump_zero] using
    (mul_le_mul_of_nonneg_left h (Real.exp_pos (1:ℝ)).le).trans_eq
      (show Real.exp 1*expNegInvGlue 1 = 1 by simpa only [seedAngularBump,zero_pow (by decide : (2:ℕ) ≠ 0),
        mul_zero,sub_zero] using seedAngularBump_zero)

theorem seedAngularBump_support : tsupport seedAngularBump ⊆ Icc (-1/2:ℝ) (1/2) := by
  apply closure_minimal _ isClosed_Icc
  intro z hz
  have h : |z| < (1/2:ℝ) := lt_of_not_ge fun hz' => hz (seedAngularBump_eq_zero_of_half_le_abs z hz')
  exact mem_Icc.mpr ⟨by simpa only [neg_div] using (abs_le.mp h.le).1, (abs_le.mp h.le).2⟩

private def seedAngularQuadratic (z : ℝ) : ℝ := 1-4*z^2

private theorem seedAngularQuadratic_smooth : ContDiff ℝ ∞ seedAngularQuadratic :=
  contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))

private theorem seedAngularQuadratic_deriv :
    deriv seedAngularQuadratic = fun z => (-8:ℝ)*z := by
  funext z
  have h := ((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id z).pow 2).const_mul 4)).deriv
  change deriv seedAngularQuadratic z = _ at h
  rw [h]
  norm_num [id]
  ring

private theorem seedAngularQuadratic_jet (z : ℝ) (hz : |z| ≤ 1) (n : ℕ) (hn : 0 < n) :
    ‖iteratedFDeriv ℝ n seedAngularQuadratic z‖ ≤ 8*(n.factorial:ℝ)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',seedAngularQuadratic_deriv]
  cases k with
  | zero =>
      simp only [iteratedDeriv_zero,Real.norm_eq_abs,abs_mul,abs_neg]
      norm_num
      linarith only [hz]
  | succ k =>
      have hD : deriv (fun z : ℝ => (-8:ℝ)*z) = fun _ => -8 := by
        funext x
        exact ((hasDerivAt_id x).const_mul (-8:ℝ)).deriv.trans (mul_one _)
      rw [iteratedDeriv_succ',hD]
      cases k with
      | zero => norm_num
      | succ k =>
          rw [iteratedDeriv_const, if_neg (Nat.succ_ne_zero _), norm_zero]
          positivity

theorem seedAngularBump_contDiff : ContDiff ℝ ∞ seedAngularBump :=
  (contDiff_const.mul expNegInvGlue.contDiff).comp seedAngularQuadratic_smooth

theorem seedAngularBump_jet (n : ℕ) (z : ℝ) :
    ‖iteratedFDeriv ℝ n seedAngularBump z‖ ≤ Real.exp 1*(130:ℝ)^n*(n.factorial:ℝ)^2 := by
  let F (s : ℝ) := Real.exp 1*expNegInvGlue s
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul expNegInvGlue.contDiff
  have hFjet (n : ℕ) (s : ℝ) :
      ‖iteratedFDeriv ℝ n F s‖ ≤ Real.exp 1*(16:ℝ)^n*(n.factorial:ℝ)^2 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv n (fun y => Real.exp 1*expNegInvGlue y) s‖ ≤ _
    rw [iteratedDeriv_const_mul_field]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos (1:ℝ)).le]
    exact (mul_le_mul_of_nonneg_left (GevreyCutoff.expNegInvGlue_gevrey_bound n s) (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc])
  by_cases hz : |z| ≤ 1
  · have hn : (n:WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    have h := EulerGevreyComposition.norm_iteratedFDeriv_comp_gevrey_at seedAngularQuadratic F n z
      (seedAngularQuadratic_smooth.contDiffAt.of_le hn) (hF.contDiffAt.of_le hn)
      (Real.exp 1) 8 1 16 (Real.exp_pos _).le (by norm_num) zero_le_one (by norm_num)
      (fun j _ => hFjet j _) (fun j hj _ => by simpa only [one_pow,mul_one] using seedAngularQuadratic_jet z hz j hj)
    norm_num only [one_mul] at h
    exact h
  · have hNear : ∀ᶠ y : ℝ in 𝓝 z, 1 < |y| :=
      (continuous_abs.continuousAt.tendsto) (Ioi_mem_nhds (lt_of_not_ge hz))
    have hZero : seedAngularBump =ᶠ[𝓝 z] (0 : ℝ → ℝ) :=
      hNear.mono fun y hy => seedAngularBump_eq_zero_of_half_le_abs y (by linarith only [hy])
    rw [(hZero.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero,Pi.zero_apply,norm_zero]; positivity
    | succ n =>
        change ‖iteratedFDeriv ℝ (n+1) (fun _ : ℝ => (0:ℝ)) z‖ ≤ _
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
        positivity

theorem seedAngularBump_gevrey : GevreyTwo seedAngularBump :=
  ⟨seedAngularBump_contDiff,Real.exp 1,130,(Real.exp_pos _).le,by norm_num,seedAngularBump_jet⟩

end ChaplyginBlowup.Seed
