import ChaplyginBlowup.OuterSeedActualFiniteSoundTailJets
import ChaplyginBlowup.OuterSeedSecondSoundRemainderBound

/-! Values and first two spatial derivatives of the same finite sound
perturbation. Its second mean correction is sampled at fixed angle, while
every remaining oscillating profile has index at least three. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.finite_sound_remainders_spatial_bounds
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (N q : ℕ) (hN : 2 ≤ N) :
    ∃ k : ℕ, ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ/μ → 1 ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space),
      let c (y : Space) := (w.ρ t y)⁻¹
      let cfin (y : Space) := ((w.v t y,c y)+
        ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ (t,y))).snd
      let rest (y : Space) := (freq^2)⁻¹*((V 2 ((t,y),0)).snd-(P₂ ((t,y),0)).snd)+
        ∑ j ∈ Finset.Icc 3 N, (freq⁻¹)^j*(V j (phaseGraph freq φ (t,y))).snd
      let δ := cfin-c
      let Z := μ^2*X^k
      ContDiff ℝ ∞ δ ∧ |δ x| ≤ Z/freq^2 ∧ ‖gradient δ x‖ ≤ Z/freq ∧
        ‖fderiv ℝ (gradient δ) x‖ ≤ Z ∧ ‖fderiv ℝ (gradient rest) x‖ ≤ Z/freq := by
  obtain ⟨p,tail⟩ := PreparedFiniteSeedHistory.finite_sound_tail_spatial_jets
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) (r := r) (M := M) (Mt := Mt) hB hR N q
  obtain ⟨G,g₁,Gjets⟩ := exists_normalizedPrimitive_profile_Gevrey
  obtain ⟨k,pay⟩ := ((HasSeedScalePowerBound.coordinate.pow p).add
    (((HasSeedScalePowerBound.const (G*5184)).mul (HasSeedScalePowerBound.coordinate.pow (5*q))))).add
    (HasSeedScalePowerBound.coordinate.pow p)
  refine ⟨k,?_⟩
  intro X τ μ freq hx ht hf w φ m a P₂ V K hist b grades t x c cfin rest δ Z
  let T := τ/μ
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let F (j : ℕ) (σ : ℝ) (y : Space) := (V j (phaseGraph σ φ (t,y))).snd
  let P0 (y : Space) := (P₂ ((t,y),0)).snd
  let V0 (y : Space) := (V 2 ((t,y),0)).snd
  let tailAt (j : ℕ) (y : Space) := ∑ i ∈ Finset.Icc j N, (freq⁻¹)^i*F i freq y
  let s (y : Space) := 2*⟪m (t,y),fderiv ℝ (w.v t) y (a (t,y))⟫_ℝ/((w.ρ t y)⁻¹*‖m (t,y)‖^2)
  let ν := angularWidth X
  let g := normalizedPrimitive period (profile ν)
  let A₀ := μ^2*X^p
  let A₁ := G*5184*(μ^2*X^(5*q))
  have xp := zero_lt_two.trans_le hx
  have x1 := one_le_two.trans hx
  have fp := zero_lt_one.trans_le hf
  have nu : 0 < ν := inv_pos.mpr (pow_pos xp _)
  have n1 : ν ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ x1)
  have g0 : |g 0| ≤ G := by simpa only [iteratedDeriv_zero,Nat.zero_add,pow_one,Nat.factorial_zero,
    Nat.cast_one,one_pow,pow_zero,mul_one] using (Gjets ν nu n1).2.2 0 0
  have A₀p : 0 ≤ A₀ := mul_nonneg (sq_nonneg _) (pow_nonneg xp.le _)
  have A₁p : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have budget : A₀+A₁+A₀ ≤ Z := (by dsimp only [A₀,A₁]; ring :
    A₀+A₁+A₀ = μ^2*((X^p+(G*5184)*X^(5*q))+X^p)).le.trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (pay X hx)) (sq_nonneg _))
  have small : A₀ ≤ Z := (by linarith only [A₀p,A₁p] : A₀ ≤ A₀+A₁+A₀).trans budget
  have two : 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by decide,hN⟩
  have data := hist
  obtain ⟨_,_,_,_,_,_,_,sp,_,_,_,_,_,_,_,sP,form,_,first,_,_,_,_,_,_,_,reg,_⟩ := data
  have read {U : SoundProfile} (sm : ContDiffOn ℝ ∞ U (S ×ˢ (univ : Set ℝ))) {θ : Space → ℝ}
      (sθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (fun y : Space => (U ((t,y),θ y)).snd) :=
    contDiffOn_univ.mp (sm.snd.comp (((contDiff_const.prodMk contDiff_id).prodMk sθ).contDiffOn)
      (fun y _ => ⟨⟨t.property,mem_univ y⟩,mem_univ _⟩))
  have phase : ContDiff ℝ ∞ (fun y : Space => φ (t,y)) := contDiffOn_univ.mp
    (sp.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have st (j : ℕ) (hj : 1 ≤ j) : ContDiff ℝ ∞ (tailAt j) := ContDiff.sum
    (fun i hi => contDiff_const.mul (read (reg i (Finset.mem_Icc.mpr ⟨hj.trans (Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2⟩)).1 (contDiff_const.mul phase)))
  have deltaEq : δ = tailAt 2 := by
    have setEq : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by ext n; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    funext y
    dsimp only [δ,cfin,Pi.sub_apply,tailAt,F]
    rw [setEq,Finset.sum_insert (by simp)]
    simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,first,mul_zero,zero_add,add_sub_cancel_left]
  obtain ⟨ss,coef⟩ := hist.second_sound_coefficient_norm_jets hx ht hN (grades 2 (by decide) hN) t
  have sV : ContDiff ℝ ∞ V0 := read (reg 2 two).1 contDiff_const
  have sP0 : ContDiff ℝ ∞ P0 := read sP contDiff_const
  have correction : ContDiff ℝ ∞ rest := (contDiff_const.mul (sV.sub sP0)).add (st 3 (by decide))
  have v0 : V0 = F 2 0 := by funext y; simp [V0,F,phaseGraph]
  have p0 : P0 = fun y => g 0 • s y := by
    funext y
    exact (form ((t,y),0) ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩).trans (mul_comm _ _)
  have top : ‖iteratedFDeriv ℝ 2 P0 x‖ ≤ A₁ := by
    rw [p0,iteratedFDeriv_const_smul_apply' (ss.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul g0 (coef 2 x) (norm_nonneg _) (zero_le_one.trans g₁)).trans_eq
    dsimp only [A₁]
    norm_num [Nat.factorial]
    rw [Nat.mul_comm q 5]
    ring
  have frozen : ‖iteratedFDeriv ℝ 2 V0 x‖ ≤ A₀ := by
    rw [v0]
    simpa only [one_pow,mul_one] using ((tail hx ht (le_refl 1) (show (0:ℝ) ≤ 0 from le_rfl)
      (show (0:ℝ) ≤ 1 from zero_le_one) hist grades t x 2 le_rfl).1 2 two)
  have twoOrders := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have corr2 : ‖iteratedFDeriv ℝ 2 (fun y => V0 y-P0 y) x‖ ≤ A₀+A₁ := by
    rw [fun_iteratedFDeriv_sub_apply (sV.contDiffAt.of_le twoOrders) (sP0.contDiffAt.of_le twoOrders)]
    exact (norm_sub_le _ _).trans (add_le_add frozen top)
  have actual (n : ℕ) (hn : n ≤ 2) (h : ℕ) (hh : 1 ≤ h) :
      ‖iteratedFDeriv ℝ n (tailAt h) x‖ ≤ A₀*(freq⁻¹)^h*freq^n :=
    (tail hx ht hf fp.le le_rfl hist grades t x n hn).2 h hh
  have srest : ‖fderiv ℝ (gradient rest) x‖ ≤ Z/freq := by
    apply (seed_scalar_hessian_le_second_derivative correction x).trans
    change ‖iteratedFDeriv ℝ 2 (fun y => (freq^2)⁻¹ • (V0 y-P0 y)+tailAt 3 y) x‖ ≤ _
    rw [fun_iteratedFDeriv_add_apply (((sV.sub sP0).const_smul _).contDiffAt.of_le twoOrders) ((st 3 (by decide)).contDiffAt.of_le twoOrders),
      iteratedFDeriv_const_smul_apply' ((sV.sub sP0).contDiffAt.of_le twoOrders)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg freq))]
    apply (add_le_add (mul_le_mul_of_nonneg_left corr2 (inv_nonneg.mpr (sq_nonneg _))) (actual 2 le_rfl 3 (by decide))).trans
    have scale : (freq^2)⁻¹ ≤ freq⁻¹ := inv_anti₀ fp (by nlinarith only [mul_le_mul_of_nonneg_left hf fp.le])
    calc
      _ ≤ freq⁻¹*(A₀+A₁)+A₀*(freq⁻¹)^3*freq^2 := add_le_add_left (mul_le_mul_of_nonneg_right scale (add_nonneg A₀p A₁p)) _
      _ = (A₀+A₁+A₀)/freq := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right budget fp.le
  rw [deltaEq]
  refine ⟨st 2 (by decide),?_,?_,?_,srest⟩
  · rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (actual 0 (by decide) 2 (by decide)).trans ((by simp [div_eq_mul_inv] :
      A₀*(freq⁻¹)^2*freq^0 = A₀/freq^2).le.trans (div_le_div_of_nonneg_right small (sq_nonneg _)))
  · rw [gradient,LinearIsometryEquiv.norm_map,← norm_iteratedFDeriv_one]
    exact (actual 1 (by decide) 2 (by decide)).trans ((by field_simp :
      A₀*(freq⁻¹)^2*freq^1 = A₀/freq).le.trans (div_le_div_of_nonneg_right small fp.le))
  · exact (seed_scalar_hessian_le_second_derivative (st 2 (by decide)) x).trans
      ((actual 2 le_rfl 2 (by decide)).trans ((by field_simp : A₀*(freq⁻¹)^2*freq^2 = A₀).le.trans small))

end ChaplyginBlowup.Seed
