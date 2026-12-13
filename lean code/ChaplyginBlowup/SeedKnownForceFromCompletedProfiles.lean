import ChaplyginBlowup.SeedPeriodicKnownForceMixedSum
import ChaplyginBlowup.SeedPeriodicFastProductMixed
import ChaplyginBlowup.SeedCompletedSourceFactorSlices

/-! In the unaveraged lower-order force each summand has two actual
profile factors. Its full state is quadratically small. The sharper
componentwise estimates for the period mean are proved separately. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
theorem known_force_from_completed_mixed_profiles {T X μ M Rm : ℝ}
    (hT : 0 < T) (hx : 0 ≤ X) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (hM : 0 ≤ M) (hm : 0 ≤ Rm)
    (b q n : ℕ) (V : ℕ → SoundProfile) (m : SpaceTime → Space)
    (t : Icc (0:ℝ) T) (i : ℕ) (hi : i ≤ b) (j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z := X^q
    let D := 4*(4*Z)
    let R := max D Rm
    let A := (‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖)*Z
    let B := D*A
    let W (k : ℕ) := D^k*(k.factorial:ℝ)^2
    let slow (h : Fin 3) := 3*((2:ℝ)^i*‖profileFastProductAtNormal (axis h)‖*A*B)
    let fast := (2:ℝ)^i*(periodicEvaluationNorm*M*(3*((2:ℝ)^i*periodicFastProductNorm*A*B)))
    let cost := (∑ _p ∈ profileLevelPairs 1 (n-1) n, ∑ h : Fin 3, slow h)+
      ∑ _p ∈ profileLevelPairs 2 (n-1) (n+1), fast
    ContDiffOn ℝ ∞ m S → (∀ p ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (V p) Ω) →
    (∀ p ∈ Finset.Icc 1 (n-1), CompletedProfileMixedGrades T X μ b q (V p)) →
    (∀ k ≤ i, SpatialGevreySup
      (fun x => orderedDerivativeWithin S (List.replicate k ((1,0):SpaceTime)) m (t,x)) M Rm) →
    SpatialGevreyL2 (profileTimeAngleSlice T (profileKnownForceWithin S n m V) t i j θ)
      (cost*W j*μ^2) (2*(2*R)) := by
  intro S Ω Z D R A B W slow fast cost sm reg grades normal
  let J (p : ℕ) (y : SpaceTime × ℝ) := fderiv ℝ (fun x => V p ((y.1.1,x),y.2)) y.1.2
  let ang (p : ℕ) (y : SpaceTime × ℝ) := fderivWithin ℝ (V p) Ω y (0,1)
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have ho : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have z₀ : 0 ≤ Z := pow_nonneg hx _
  have d₀ : 0 ≤ D := by dsimp only [D]; positivity
  have r₀ : 0 ≤ R := d₀.trans (le_max_left _ _)
  have a₀ : 0 ≤ A := mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) z₀
  have b₀ : 0 ≤ B := mul_nonneg d₀ a₀
  have w₀ (l : ℕ) : 0 ≤ W l := mul_nonneg (pow_nonneg d₀ _) (sq_nonneg _)
  have factors (p : ℕ) (hp : p ∈ Finset.Icc 1 (n-1)) (k : ℕ) (hk : k ≤ i) (l : ℕ) :=
    (grades p hp).source_factor_slices hT hx hμ hu t k (hk.trans hi) l θ (reg p hp)
  have left (p : ℕ) (hp : p ∈ Finset.Icc 1 (n-1)) (l k : ℕ) (hk : k ≤ i) :
      SpatialGevreySup (profileTimeAngleSlice T (V p) t k l θ) ((A*μ)*W l) R :=
    spatialGevreySup_mono (mul_nonneg (mul_nonneg a₀ hμ) (w₀ l)) d₀ le_rfl (le_max_left _ _)
      (factors p hp k hk l).1
  have right {u : Space → SoundState} (l : ℕ) (h : SpatialGevreyL2 u ((B*μ)*W l) D) :
      SpatialGevreyL2 u ((B*μ)*W l) R :=
    spatialGevreyL2_mono (mul_nonneg (mul_nonneg b₀ hμ) (w₀ l)) d₀ le_rfl (le_max_left _ _) h
  have pair {lo d : ℕ} (base : 1 ≤ lo) {p : ℕ × ℕ} (hp : p ∈ profileLevelPairs lo (n-1) d) :
      p.1 ∈ Finset.Icc 1 (n-1) ∧ p.2 ∈ Finset.Icc 1 (n-1) := by
    obtain ⟨lp,rp⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact ⟨Finset.mem_Icc.mpr ⟨base.trans (Finset.mem_Icc.mp lp).1,(Finset.mem_Icc.mp lp).2⟩,
      Finset.mem_Icc.mpr ⟨base.trans (Finset.mem_Icc.mp rp).1,(Finset.mem_Icc.mp rp).2⟩⟩
  have sumEstimate := periodic_known_force_mixed_sum (R := 2*(2*R)) hT n m V t i j θ
    (fun _ h => slow h*W j*μ^2) (fun _ => fast*W j*μ^2) sm reg
  have total := sumEstimate (fun p hp h => by
    obtain ⟨lp,rp⟩ := pair (lo := 1) le_rfl hp
    have regular : ContDiffOn ℝ ∞ (J p.2) Ω :=
      (((reg p.2 rp).fderivWithin ho (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := inc))).congr
        (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) ((reg p.2 rp).differentiableOn (by simp)))
    let op := profileFastProductAtNormal (axis h)
    have estimate := uniform_angular_time_product op hT r₀ d₀ (mul_nonneg a₀ hμ) (mul_nonneg b₀ hμ)
      i j t θ (V p.1) (fun y => J p.2 y (axis h)) (reg p.1 lp)
      (regular.clm_apply (contDiffOn_const (c := axis h)))
      (fun l _ k hk => left p.1 lp l k hk) (fun l _ k hk => right l ((factors p.2 rp k hk l).2.1 h))
    have amount : 3*((2:ℝ)^i*‖op‖*(A*μ)*(B*μ))*W j = slow h*W j*μ^2 := by
      dsimp only [slow,op]; ring
    rw [amount] at estimate
    have s₀ : 0 ≤ slow h := by dsimp only [slow]; positivity
    exact spatialGevreyL2_mono (mul_nonneg (mul_nonneg s₀ (w₀ j)) (sq_nonneg μ))
      (mul_nonneg (by norm_num) r₀) le_rfl (by linarith only [r₀]) estimate)
    (fun p hp => by
      obtain ⟨lp,rp⟩ := pair (lo := 2) (by decide) hp
      have regular : ContDiffOn ℝ ∞ (ang p.2) Ω :=
        ((reg p.2 rp).fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))
      have estimate := periodic_fast_product_mixed hT r₀ d₀ hM (mul_nonneg a₀ hμ) (mul_nonneg b₀ hμ)
        t i j θ m (V p.1) (ang p.2) sm (reg p.1 lp) regular
        (fun k hk => spatialGevreySup_mono hM hm le_rfl (le_max_right _ _) (normal k hk))
        (fun l _ k hk => left p.1 lp l k hk) (fun l _ k hk => right l (factors p.2 rp k hk l).2.2)
      have amount : (2:ℝ)^i*(periodicEvaluationNorm*M*((3*((2:ℝ)^i*periodicFastProductNorm*(A*μ)*(B*μ)))*W j)) =
          fast*W j*μ^2 := by dsimp only [fast]; ring
      rw [amount] at estimate
      exact estimate)
  simpa only [cost,add_mul,Finset.sum_mul] using total

end ChaplyginBlowup.Seed
