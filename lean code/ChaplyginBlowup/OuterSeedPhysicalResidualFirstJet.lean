import ChaplyginBlowup.OuterSeedParentPhaseSliceC1
import ChaplyginBlowup.OuterSeedClosedProfileJetSpatialAngle
import ChaplyginBlowup.OuterSeedCoefficientFirstBound
import ChaplyginBlowup.OuterSeedClosedMomentumJacobian

/-! Use the actual prepared parent and completed profiles to pay the
momentum Jacobian and the relative mass residual of the same representative.
The differentiated momentum component loses one fast frequency. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.physical_residual_coefficient_spatial_angle
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) (N q : ℕ) :
    ∃ k : ℕ, ∀ {X τ μ : ℝ}, 2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, 1 ≤ b → (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ∀ (t : Icc (0:ℝ) (τ/μ)) (i : ℕ) (p : Space × ℝ),
      SeedPointFirstBound (fun y : Space × ℝ => soundProfileCoefficientWithin S N i W φ V ((t,y.1),y.2)) p (μ*X^k) := by
  obtain ⟨C,_,parent⟩ := PreparedFiniteSeedHistory.parent_phase_slice_c1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨p,hp⟩ := HasSeedScalePowerBound.const C
  let m := max p (3*q+8)
  obtain ⟨k,coef⟩ := finite_seed_coefficient_first_bound N m
  refine ⟨k,?_⟩
  intro X τ μ hx ht hm hu w φ n a P₂ V K hist b hb grades S W t i y
  have x1 := one_le_two.trans hx
  have tp := div_pos ht hm
  have hparent := parent ht hm hu hist t
  have copy := hist
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := copy
  have grow : C ≤ X^m := ((le_abs_self _).trans (hp X hx)).trans (pow_le_pow_right₀ x1 (le_max_left _ _))
  have scale : μ*X^(3*q+8) ≤ μ*X^m := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ x1 (le_max_right _ _)) hm.le
  obtain ⟨s₀,s₁,s₂,pc⟩ := hparent
  obtain ⟨h₀,h₁,h₂⟩ := pc y
  apply coef hx hm.le hu φ W V t y ⟨s₀.differentiable (by simp) y,h₀.1.trans grow,h₀.2.trans grow⟩
    ⟨s₁.differentiable (by simp) y,h₁.1.trans grow,h₁.2.trans grow⟩
    ⟨s₂.differentiable (by simp) y,h₂.1.trans grow,h₂.2.trans grow⟩ _ i
  intro j hj
  have grade := grades j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  obtain ⟨sF,F⟩ := grade.closed_state_spatial_angle tp hx hm.le hu hb t (reg j hj).1
  obtain ⟨sJ,J⟩ := grade.closed_first_jet_spatial_angle tp hx hm.le hu hb t (reg j hj).1
  exact ⟨⟨sF.differentiable (by simp) y,(F y).1.trans scale,(F y).2.trans scale⟩,
    ⟨sJ.differentiable (by simp) y,(J y).1.trans scale,(J y).2.trans scale⟩⟩

theorem PreparedFiniteSeedHistory.physical_residual_jacobian_at_frequency
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) (N q : ℕ) :
    ∃ k : ℕ, ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 → 1 ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, 1 ≤ b → (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ G : SpaceTime → SoundState, ContDiff ℝ 2 G → EqOn G U S → ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space),
      let v (z : SpaceTime) := (G z).fst
      let ρ (z : SpaceTime) := (G z).snd⁻¹
      ‖velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤ (μ*X^k)*((freq⁻¹)^N*freq) ∧
        (1/2 ≤ (G (t,x)).snd → |relativeMassResidual ρ v (t,x)| ≤ (μ*X^k)*(freq⁻¹)^N) := by
  obtain ⟨p,coef⟩ := PreparedFiniteSeedHistory.physical_residual_coefficient_spatial_angle
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt N q
  let I := Finset.Icc N (2*N)
  let A₀ := (I.card:ℝ)
  let J := max 2 (max 1 B)
  obtain ⟨k,pay⟩ := ((HasSeedScalePowerBound.const J).mul (HasSeedScalePowerBound.const A₀)).mul
    (HasSeedScalePowerBound.coordinate.pow p)
  refine ⟨k,?_⟩
  intro X τ μ freq hx ht hm hu hf w φ m a P₂ V K hist b hb grades S W U G sG agree t x v ρ
  let E (i : ℕ) (y : Space × ℝ) := soundProfileCoefficientWithin S N i W φ V ((t,y.1),y.2)
  let z : Space × ℝ := (x,freq*φ (t,x))
  let d (i : ℕ) := (freq⁻¹)^(i-N)
  let scale := μ*X^p
  have positive := zero_lt_one.trans_le hf
  have scale₀ : 0 ≤ scale := mul_nonneg hm.le (pow_nonneg (zero_lt_two.trans_le hx).le _)
  have d₀ (i : ℕ) : 0 ≤ d i := pow_nonneg (inv_nonneg.mpr positive.le) _
  have d₁ (i : ℕ) : d i ≤ 1 := pow_le_one₀ (inv_nonneg.mpr positive.le) (inv_le_one_of_one_le₀ hf)
  have full (i : ℕ) : SeedPointFirstBound (E i) z scale := coef hx ht hm hu hist hb grades t i z
  have sum {u : ℕ → ℝ} (hu : ∀ i ∈ I, u i ≤ scale) : ∑ i ∈ I, d i*u i ≤ A₀*scale :=
    (Finset.sum_le_sum (fun i hi => (mul_le_mul_of_nonneg_left (hu i hi) (d₀ i)).trans
      (mul_le_of_le_one_left scale₀ (d₁ i)))).trans_eq (by simp [A₀])
  have px : J*(A₀*scale) ≤ μ*X^k := (by dsimp only [scale]; ring :
    J*(A₀*scale) = μ*(J*A₀*X^p)).le.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (pay X hx)) hm.le)
  have mass := hist.closed_sound_residual_on_representative ht hm positive G sG agree (t,x) ⟨t.property,mem_univ _⟩
  have e := (hist.closed_momentum_jacobian_from_coefficients ht hm hf G sG agree t x).2
  have fst (i : ℕ) : ‖fderiv ℝ (fun y => (E i y).fst) z‖ ≤ scale := by
    have eq := ((full i).diff.hasFDerivAt.fst).fderiv
    rw [eq]
    exact (((ContinuousLinearMap.fst ℝ Space ℝ).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ Space ℝ) (norm_nonneg _))).trans ((one_mul _).le.trans (full i).derivative)
  have ge₀ : 0 ≤ A₀*scale := mul_nonneg (Nat.cast_nonneg _) scale₀
  have n₀ := pow_nonneg (inv_nonneg.mpr positive.le) N
  constructor
  · apply e.trans
    calc
      _ ≤ (freq⁻¹)^N*(freq*max 1 B)*(A₀*scale) := mul_le_mul_of_nonneg_left (sum (fun i _ => fst i)) (by positivity)
      _ = ((max 1 B)*(A₀*scale))*((freq⁻¹)^N*freq) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_right _ _) ge₀).trans px) (mul_nonneg n₀ positive.le)
  · intro low
    have gp : 0 < (G (t,x)).snd := (by norm_num : (0:ℝ)<1/2).trans_le low
    have scalar := congrArg Prod.snd mass
    change (soundResidual v (fun z => (G z).snd) (t,x)).snd = _ at scalar
    have ub : |∑ i ∈ I, d i*(E i z).snd| ≤ A₀*scale := by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      simp_rw [abs_mul,abs_of_nonneg (d₀ _)]
      exact sum (fun i _ => (_root_.norm_snd_le (E i z)).trans (full i).value)
    rw [relativeMassResidual_inv_sound_eq_neg_soundResidual_div gp.ne',scalar,abs_div,abs_neg,abs_of_pos gp]
    simp only [normalizedProfileRemainderWithin,Prod.smul_snd,Prod.snd_sum,smul_eq_mul,abs_mul,abs_of_nonneg n₀]
    apply (div_le_div_of_nonneg_left (mul_nonneg n₀ (abs_nonneg _)) (by norm_num : (0:ℝ)<1/2) low).trans
    calc
      _ ≤ ((freq⁻¹)^N*(A₀*scale))/(1/2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ub n₀) (by norm_num)
      _ = (2*(A₀*scale))*(freq⁻¹)^N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_left _ _) ge₀).trans px) n₀

end ChaplyginBlowup.Seed
