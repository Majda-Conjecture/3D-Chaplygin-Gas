import ChaplyginBlowup.SeedPhysicalProfileFullTensors
import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.SeedPhaseGraphFromNormal
import ChaplyginBlowup.SeedPolynomialScaleArithmetic

/-! Two spatial derivatives cost at most two fast frequencies on the actual
moving phase graph. Consequently a tail beginning at the third coefficient
still gains one inverse frequency after taking its Hessian. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

theorem PreparedFiniteSeedHistory.finite_sound_tail_spatial_jets
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (N q : ℕ) :
    ∃ k : ℕ, ∀ {X τ μ freq σ : ℝ}, 2 ≤ X → 0 < τ/μ → 1 ≤ freq → 0 ≤ σ → σ ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space) (n : ℕ), n ≤ 2 →
      let packet (j : ℕ) (y : Space) := (V j (phaseGraph σ φ (t,y))).snd
      (∀ j ∈ Finset.Icc 1 N, ‖iteratedFDeriv ℝ n (packet j) x‖ ≤ μ^2*X^k*freq^n) ∧
      ∀ h : ℕ, 1 ≤ h →
        ‖iteratedFDeriv ℝ n (fun y => ∑ j ∈ Finset.Icc h N, (freq⁻¹)^j*packet j y) x‖ ≤
          μ^2*X^k*(freq⁻¹)^h*freq^n := by
  let J := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let D := 1+(1+‖J‖*B)*((1+3*R)^2*4)
  let cost := 128*D^2
  let cardinal := ((Finset.Icc 0 N).card : ℝ)+1
  obtain ⟨k,pay⟩ := ((HasSeedScalePowerBound.const cardinal).mul (HasSeedScalePowerBound.const cost)).mul
    (HasSeedScalePowerBound.coordinate.pow (3*q))
  refine ⟨k,?_⟩
  intro X τ μ freq σ hx ht hf hσ σf w φ m a P₂ V K hist b grades t x n hn packet
  let T := τ/μ
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let F (j : ℕ) (p : Space × ℝ) := (V j ((t,p.1),p.2)).snd
  let base (y : Space) := (y,φ (t,y))
  let L := phaseFrequencyScale (X := Space) σ
  let Γ := L ∘ base
  let Z := μ^2*X^(3*q)
  have xp := zero_lt_two.trans_le hx
  have x1 := one_le_two.trans hx
  have fp := zero_lt_one.trans_le hf
  have Z₀ : 0 ≤ Z := mul_nonneg (sq_nonneg _) (pow_nonneg xp.le _)
  have d1 : 1 ≤ D := le_add_of_nonneg_right (by dsimp only [J]; positivity)
  have d₀ := zero_le_one.trans d1
  have data := hist
  obtain ⟨_,_,_,_,_,_,_,sp,sm,_,_,_,geo,_,_,_,_,_,_,_,_,_,gm,_,_,_,reg,_⟩ := data
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : SpaceTime → E}
      (h : ContDiffOn ℝ ∞ u S) : ContDiff ℝ ∞ (fun y : Space => u (t,y)) :=
    contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have smooth (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiff ℝ ∞ (F j) := contDiffOn_univ.mp
    ((reg j hj).1.snd.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun y _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩))
  have sb : ContDiff ℝ ∞ base := contDiff_id.prodMk (slice sp)
  have sg : ContDiff ℝ ∞ Γ := L.contDiff.comp sb
  have sc (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ContDiff ℝ ∞ (packet j) := (smooth j hj).comp sg
  have parent := seedPhaseGraph_positiveJets_of_normal hB hR (slice sp) (slice sm)
    (fun y => (geo (t,y) ⟨t.property,mem_univ _⟩).1) (gm t).1
  have capL : ‖L‖ ≤ freq := by
    apply opNorm_le_bound _ fp.le
    intro y
    change ‖(y.1,σ*y.2)‖ ≤ freq*‖y‖
    apply norm_prod_le_iff.mpr
    exact ⟨(norm_fst_le y).trans (le_mul_of_one_le_left (norm_nonneg _) hf),by
      rw [norm_mul,Real.norm_of_nonneg hσ]
      exact mul_le_mul σf (norm_snd_le _) (norm_nonneg _) fp.le⟩
  have graph (i : ℕ) (hi : 1 ≤ i) (hi₂ : i ≤ n) : ‖iteratedFDeriv ℝ i Γ x‖ ≤ (freq*D)^i := by
    have raw := L.norm_iteratedFDeriv_comp_left (x := x) sb.contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)
    have ge : ‖iteratedFDeriv ℝ i base x‖ ≤ D := by
      have h := parent i hi x
      have step : weight i 0 (1+3*R) ≤ (1+3*R)^2*4 := by
        have rad : 1 ≤ 1+3*R := by linarith only [hR]
        have fact : (i.factorial:ℝ)^2 ≤ 4 := by
          have e : i=1 ∨ i=2 := by omega
          rcases e with rfl | rfl <;> norm_num [Nat.factorial]
        simp only [weight,zero_mul,Real.exp_zero,mul_one]
        exact mul_le_mul (pow_le_pow_right₀ rad (hi₂.trans hn)) fact (sq_nonneg _) (by positivity)
      exact h.trans ((mul_le_mul_of_nonneg_left step (by positivity)).trans (le_add_of_nonneg_left zero_le_one))
    exact raw.trans ((mul_le_mul capL ge (norm_nonneg _) fp.le).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hf d1) hi))
  have raw (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ‖iteratedFDeriv ℝ n (packet j) x‖ ≤ (cost*Z)*freq^n := by
    have limits (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (F j) (Γ x)‖ ≤ 64*Z := by
      have low := ((grades j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).full_tensors ht t
        0 i (Nat.zero_le _) (reg j hj).1).2.2.1 (Γ x)
      have exponent : q*(i+1) ≤ 3*q := by nlinarith only [Nat.mul_le_mul_left q (hi.trans hn)]
      have fcap : (i.factorial:ℝ)^2 ≤ 4 := by
        have e : i=0 ∨ i=1 ∨ i=2 := by omega
        rcases e with rfl | rfl | rfl <;> norm_num [Nat.factorial]
      have pcap : (4:ℝ)^i ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (hi.trans hn)).trans_eq (by norm_num)
      apply low.trans
      apply (mul_le_mul pcap (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ x1 exponent)
        fcap (sq_nonneg _) (pow_nonneg xp.le _)) (sq_nonneg μ)) (by positivity) (by norm_num)).trans_eq
      dsimp only [Z]
      ring
    have read := norm_iteratedFDeriv_comp_le (smooth j hj) sg (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) x limits graph
    have nf : (n.factorial:ℝ) ≤ 2 := by
      have e : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases e with rfl | rfl | rfl <;> norm_num [Nat.factorial]
    apply read.trans
    rw [mul_pow]
    calc
      _ ≤ (2*(64*Z))*(freq^n*D^2) := by gcongr
      _ = _ := by dsimp only [cost]; ring
  let H := cost*Z
  have H₀ : 0 ≤ H := by dsimp only [H,cost]; positivity
  have big : cardinal*H ≤ μ^2*X^k := by
    have := (le_abs_self _).trans (pay X hx)
    exact (by dsimp only [H,Z]; ring : cardinal*H = μ^2*(cardinal*cost*X^(3*q))).le.trans (mul_le_mul_of_nonneg_left this (sq_nonneg _))
  have oneC : 1 ≤ cardinal := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have one := (le_mul_of_one_le_left H₀ oneC).trans big
  refine ⟨fun j hj => (raw j hj).trans (mul_le_mul_of_nonneg_right one (pow_nonneg fp.le _)),?_⟩
  intro h h₁
  let I := Finset.Icc h N
  have incl : I ⊆ Finset.Icc 1 N := fun j hj => Finset.mem_Icc.mpr ⟨h₁.trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩
  have card : (I.card:ℝ) ≤ cardinal := by
    have subset : I ⊆ Finset.Icc 0 N := fun j hj => Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp hj).2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card subset)).trans (le_add_of_nonneg_right zero_le_one)
  have cap (j : ℕ) (hj : j ∈ I) : ‖iteratedFDeriv ℝ n (fun y => (freq⁻¹)^j*packet j y) x‖ ≤
      (freq⁻¹)^h*(H*freq^n) := by
    change ‖iteratedFDeriv ℝ n (fun y => (freq⁻¹)^j • packet j y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((sc j (incl hj)).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)),
      norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr fp.le) _)]
    exact mul_le_mul (pow_le_pow_of_le_one (inv_nonneg.mpr fp.le) (inv_le_one_of_one_le₀ hf)
      (Finset.mem_Icc.mp hj).1) (raw j (incl hj)) (norm_nonneg _) (by positivity)
  rw [iteratedFDeriv_fun_sum_apply (fun j hj => (contDiff_const.mul (sc j (incl hj))).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))]
  apply (norm_sum_le _ _).trans ((Finset.sum_le_sum cap).trans ?_)
  calc
    _ = ((I.card:ℝ)*H)*(freq⁻¹)^h*freq^n := by simp [I]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right card H₀).trans big) (pow_nonneg (inv_nonneg.mpr fp.le) _)) (pow_nonneg fp.le _)

end ChaplyginBlowup.Seed
