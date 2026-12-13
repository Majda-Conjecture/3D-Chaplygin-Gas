import ChaplyginBlowup.SeedPeriodicProductOperatorNorm
import ChaplyginBlowup.SeedPolynomialScaleArithmetic

/-! A finite set of profile pairs costs only a fixed power of the seed
scale. The exponent is uniform over the selected time orders and all
spatial and angular orders. -/
noncomputable section
open ContinuousLinearMap
namespace ChaplyginBlowup.Seed
open Acoustic

theorem HasSeedScalePowerBound.finset_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ I, HasSeedScalePowerBound (f i)) :
    HasSeedScalePowerBound (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using HasSeedScalePowerBound.const 0
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
def periodicKnownForceCost (n i : ℕ) (Z M : ℝ) : ℝ :=
  let D := 4*(4*Z)
  let A := (‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖)*Z
  let B := D*A
  (∑ _p ∈ profileLevelPairs 1 (n-1) n,
    ∑ h : Fin 3, 3*((2:ℝ)^i*‖profileFastProductAtNormal (axis h)‖*A*B))+
    ∑ _p ∈ profileLevelPairs 2 (n-1) (n+1),
      (2:ℝ)^i*(periodicEvaluationNorm*M*(3*((2:ℝ)^i*periodicFastProductNorm*A*B)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
theorem periodicKnownForceCost_nonneg {Z M : ℝ} (hz : 0 ≤ Z) (hm : 0 ≤ M) (n i : ℕ) :
    0 ≤ periodicKnownForceCost n i Z M := by
  have op₀ := periodicFastProductNorm_nonneg
  have ev₀ := periodicEvaluationNorm_nonneg
  dsimp only [periodicKnownForceCost]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
theorem periodicKnownForceCost_scale (b n q : ℕ) (M R : ℝ) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ i ≤ b,
      periodicKnownForceCost n i (X^q) M ≤ X^p ∧ 4*(4*X^q) ≤ X^p ∧ 2*(2*max (4*(4*X^q)) R) ≤ X^p := by
  let D (X : ℝ) := 4*(4*X^q)
  let U (X : ℝ) := 2*(2*max (D X) R)
  let f (i : ℕ) (X : ℝ) := periodicKnownForceCost n i (X^q) M
  have z := HasSeedScalePowerBound.coordinate.pow q
  have d : HasSeedScalePowerBound D := (HasSeedScalePowerBound.const 4).mul ((HasSeedScalePowerBound.const 4).mul z)
  have u : HasSeedScalePowerBound U := (HasSeedScalePowerBound.const 2).mul
    ((HasSeedScalePowerBound.const 2).mul (d.max (HasSeedScalePowerBound.const R)))
  have cost (i : ℕ) : HasSeedScalePowerBound (f i) := by
    dsimp only [f,periodicKnownForceCost]
    apply HasSeedScalePowerBound.add
    · apply HasSeedScalePowerBound.finset_sum
      intro _ _
      apply HasSeedScalePowerBound.finset_sum
      intro h _
      repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.mul
    · apply HasSeedScalePowerBound.finset_sum
      intro _ _
      repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.mul
  choose e he using cost
  obtain ⟨a,ha⟩ := d
  obtain ⟨c,hc⟩ := u
  classical
  let top := (Finset.range (b+1)).sup e
  let p := max top (max a c)
  refine ⟨p,?_⟩
  intro X hX i hi
  have hx := one_le_two.trans hX
  have hp (k : ℕ) (hk : k ≤ p) : X^k ≤ X^p := pow_le_pow_right₀ hx hk
  have itop : e i ≤ top := Finset.le_sup (f := e) (Finset.mem_range.mpr (by omega))
  have ca : a ≤ p := (le_max_left a c).trans (le_max_right _ _)
  have cc : c ≤ p := (le_max_right a c).trans (le_max_right _ _)
  exact ⟨(le_abs_self _).trans ((he i X hX).trans (hp _ (itop.trans (le_max_left _ _)))),
    (le_abs_self _).trans ((ha X hX).trans (hp _ ca)),
    (le_abs_self _).trans ((hc X hX).trans (hp _ cc))⟩

end ChaplyginBlowup.Seed
