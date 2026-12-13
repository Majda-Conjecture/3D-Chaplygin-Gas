import ChaplyginBlowup.SeedResidualTailQuadraticMixed
import ChaplyginBlowup.SeedPeriodicForceScale
import ChaplyginBlowup.SeedPreparedNormalAllTime

/-! A single exponent pays all quadratic coefficients left after cancellation,
including the pairs that contain the leading profile. The normal and its
time derivatives are taken from the selected background. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
theorem PreparedFiniteSeedHistory.quadratic_residual_on_physical_scale (N b q : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let D := X^p
    (∀ h ∈ Finset.Icc 1 N, CompletedProfileMixedGrades T X μ b q (V h)) →
    ∀ k ≤ 2*N, ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j θ,
    ContDiffOn ℝ ∞ (residualTailQuadraticWithin S N k m V) (S ×ˢ (univ : Set ℝ)) ∧ SpatialGevreyL2
      (profileTimeAngleSlice T (residualTailQuadraticWithin S N k m V) t i j θ)
      ((D*(D^j*(j.factorial:ℝ)^2))*μ^2) D := by
  obtain ⟨C,Rc,hC,hRc,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  let d (X : ℝ) := 4*(4*X^q)
  let z (X : ℝ) := (‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖)*X^q
  let y (X : ℝ) := d X*z X
  let rad (X : ℝ) := 2*(2*max (d X) Rc)
  let cost (s : ℕ × ℕ) (X : ℝ) :=
    (∑ _p ∈ profileLevelPairs 1 N s.2, ∑ h : Fin 3, 3*((2:ℝ)^s.1*‖profileFastProductAtNormal (axis h)‖*z X*y X))+
      ∑ _p ∈ profileLevelPairs 1 N (s.2+1),
        (2:ℝ)^s.1*(periodicEvaluationNorm*C*(3*((2:ℝ)^s.1*periodicFastProductNorm*z X*y X)))
  have poly := HasSeedScalePowerBound.coordinate.pow q
  have pd : HasSeedScalePowerBound d := (HasSeedScalePowerBound.const 4).mul ((HasSeedScalePowerBound.const 4).mul poly)
  have pz : HasSeedScalePowerBound z := (HasSeedScalePowerBound.const _).mul poly
  have py : HasSeedScalePowerBound y := pd.mul pz
  have pr : HasSeedScalePowerBound rad := (HasSeedScalePowerBound.const 2).mul
    ((HasSeedScalePowerBound.const 2).mul (pd.max (HasSeedScalePowerBound.const Rc)))
  have pc (s : ℕ × ℕ) : HasSeedScalePowerBound (cost s) := by
    dsimp only [cost]
    apply HasSeedScalePowerBound.add
    · apply HasSeedScalePowerBound.finset_sum
      intro p _
      apply HasSeedScalePowerBound.finset_sum
      intro h _
      repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.mul
    · apply HasSeedScalePowerBound.finset_sum
      intro p _
      repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.mul
  have each (s : ℕ × ℕ) := ((pc s).max pd).max pr
  choose expon bound using each
  let finite := (Finset.range (b+1)).product (Finset.range (2*N+1))
  let p := finite.sup expon
  refine ⟨p,?_⟩
  intro X hx τ μ hτ hμ hu w φ m a P₂ V K hist T S D grades k hk t i hi j θ
  have hx₁ := one_le_two.trans hx
  have hx₀ := zero_le_one.trans hx₁
  have pay := (le_abs_self _).trans ((bound (i,k) X hx).trans
    (pow_le_pow_right₀ hx₁ (Finset.le_sup (f := expon)
      (show (i,k) ∈ finite from Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩))))
  change max (max (cost (i,k) X) (d X)) (rad X) ≤ D at pay
  obtain ⟨caps,hrr⟩ := max_le_iff.mp pay
  obtain ⟨hc,hd⟩ := max_le_iff.mp caps
  have d₀ : 0 ≤ d X := by dsimp only [d]; positivity
  have cnh := periodicFastProductNorm_nonneg
  have enh := periodicEvaluationNorm_nonneg
  have z₀ : 0 ≤ z X := mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hx₀ _)
  have y₀ : 0 ≤ y X := mul_nonneg d₀ z₀
  have c₀ : 0 ≤ cost (i,k) X := by
    dsimp only [cost]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
  have zD : 0 ≤ D := pow_nonneg hx₀ _
  have reg := hist
  obtain ⟨_,_,_,_,_,_,_,_,sm,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := reg
  have g := residual_tail_quadratic_mixed (div_pos hτ hμ) hx₀ hμ.le hu hC.le hRc.le b q N k V m t i hi j θ
    sm (fun h hh => (regular h hh).1) grades (fun u uh => spatialGevreySup_mono
      (mul_nonneg hC.le (pow_nonneg hμ.le _)) hRc.le (mul_le_of_le_one_right hC.le (pow_le_one₀ hμ.le hu))
      le_rfl (normal hτ hμ hu hist t u (uh.trans hi)))
  have raw : SpatialGevreyL2 (profileTimeAngleSlice T (residualTailQuadraticWithin S N k m V) t i j θ)
      ((cost (i,k) X*(d X^j*(j.factorial:ℝ)^2))*μ^2) (rad X) := g.2
  have radius₀ : 0 ≤ rad X := by dsimp only [rad]; positivity
  have changeFactor := mul_le_mul hc (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d₀ hd j) (sq_nonneg _))
    (mul_nonneg (pow_nonneg d₀ _) (sq_nonneg (j.factorial:ℝ))) zD
  have raw_nonneg : 0 ≤ (cost (i,k) X*(d X^j*(j.factorial:ℝ)^2))*μ^2 :=
    mul_nonneg (mul_nonneg c₀ (mul_nonneg (pow_nonneg d₀ j) (sq_nonneg (j.factorial:ℝ)))) (sq_nonneg μ)
  exact ⟨g.1,spatialGevreyL2_mono raw_nonneg radius₀
    (mul_le_mul_of_nonneg_right changeFactor (sq_nonneg μ)) hrr raw⟩

end ChaplyginBlowup.Seed
