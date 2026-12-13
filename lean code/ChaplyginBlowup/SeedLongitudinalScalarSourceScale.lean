import ChaplyginBlowup.SeedCompatibleFixedAngleMixedRates

/-! Pay for the two actual source components in the scalar remainder
with the same spatial scale as its linear part. All exponents are
chosen before Mach, time, and the spatial or angular derivative. -/
noncomputable section
open ContinuousLinearMap
namespace ChaplyginBlowup.Seed

theorem longitudinal_scalar_source_scale (b k d p : ℕ) (C H D : ℝ) :
    ∃ s : ℕ, ∀ X ≥ (2:ℝ),
      let Z := X^k
      let Y := C*X^d
      let A := 4*Z
      let r := max D (max A Y)
      let pm := (1+‖WithLp.fstL 2 ℝ ℝ Space‖)*Y
      let pf := ‖snd ℝ Space ℝ‖*X^p
      longitudinalScalarCost b r H*Z+(pm+pf) ≤ X^s ∧ A ≤ X^s ∧ 8*r ≤ X^s := by
  let Z (X : ℝ) := X^k
  let Y (X : ℝ) := C*X^d
  let A (X : ℝ) := 4*Z X
  let r (X : ℝ) := max D (max (A X) (Y X))
  let cost (X : ℝ) := longitudinalScalarCost b (r X) H*Z X+
    ((1+‖WithLp.fstL 2 ℝ ℝ Space‖)*Y X+‖snd ℝ Space ℝ‖*X^p)
  have hz : HasSeedScalePowerBound Z := HasSeedScalePowerBound.coordinate.pow k
  have hy : HasSeedScalePowerBound Y := (HasSeedScalePowerBound.const C).mul (HasSeedScalePowerBound.coordinate.pow d)
  have ha : HasSeedScalePowerBound A := (HasSeedScalePowerBound.const 4).mul hz
  have hr : HasSeedScalePowerBound r := (HasSeedScalePowerBound.const D).max (ha.max hy)
  have hc : HasSeedScalePowerBound cost := ((longitudinalScalarCost_polynomial b H hr).mul hz).add
    (((HasSeedScalePowerBound.const _).mul hy).add ((HasSeedScalePowerBound.const _).mul (HasSeedScalePowerBound.coordinate.pow p)))
  obtain ⟨s,cap⟩ := hc.max (ha.max ((HasSeedScalePowerBound.const 8).mul hr))
  refine ⟨s,?_⟩
  intro X hX
  have bound := (le_abs_self _).trans (cap X hX)
  exact ⟨(le_max_left _ _).trans bound, ((le_max_left _ _).trans (le_max_right _ _)).trans bound,
    ((le_max_right _ _).trans (le_max_right _ _)).trans bound⟩

end ChaplyginBlowup.Seed
