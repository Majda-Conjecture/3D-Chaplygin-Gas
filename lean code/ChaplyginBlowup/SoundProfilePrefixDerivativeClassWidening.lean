import ChaplyginBlowup.SoundProfileClosedCostInduction

/-! Share derivative constants with the same completed profile functions.
Only the bound parameters grow; the profiles, equations and caps are retained. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Acoustic

/-- Enlarge the derivative class without changing any profile function. -/
def ClosedSoundProfilePrefix.widen_derivative_class
    {T a R : ℝ} {N n : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading)
    (A r : ℝ) (hA : P.A ≤ A) (hr : P.r ≤ r) :
    ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading := by
  refine { P with
    A := A
    r := r
    exponent_nonneg := P.exponent_nonneg.trans hA
    radius_one_le := P.radius_one_le.trans hr
    mean_bounds := ?_
    oscillation_bounds := ?_ }
  case refine_2 =>
    exact fun i hi => (P.oscillation_bounds i hi).mono hA (zero_le_one.trans P.radius_one_le)
      hr le_rfl (fun j _ => (P.caps_nonneg i j).2)
  case refine_1 =>
    exact fun i hi => (P.mean_bounds i hi).mono hA (zero_le_one.trans P.radius_one_le)
      hr le_rfl (fun j _ => (P.caps_nonneg i j).1)

/-- Joining a second derivative class has an explicit logarithmic price.
The means, oscillations and every cap stay literally the same. -/
theorem ClosedSoundProfilePrefix.exists_same_profiles_with_derivative_class
    {T a R U UA : ℝ} {N n : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading)
    (hCost : P.CommonCostBound U UA) (A r : ℝ) :
    ∃ Q : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading,
      Q.mean = P.mean ∧ Q.oscillation = P.oscillation ∧
      Q.meanCap = P.meanCap ∧ Q.oscillationCap = P.oscillationCap ∧
      Q.A = max P.A A ∧ Q.r = max P.r r ∧
      Q.CommonCostBound (max U (Real.log (max 1 r))) (max UA (1+A)) := by
  let Q := P.widen_derivative_class (max P.A A) (max P.r r) (le_max_left _ _) (le_max_left _ _)
  refine ⟨Q,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  case refine_2 =>
    change max P.r r ≤ Real.exp (max U (Real.log (max 1 r)))
    refine max_le (hCost.2.1.trans (Real.exp_le_exp.mpr (le_max_left _ _))) ?_
    calc
      r ≤ max 1 r := le_max_right _ _
      _ = Real.exp (Real.log (max 1 r)) :=
        (Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)
  case refine_1 =>
    change 1+max P.A A ≤ max UA (1+A)
    rw [add_max]
    exact max_le (hCost.1.trans (le_max_left _ _)) (le_max_right _ _)
  case refine_3 =>
    exact fun i hi j => ⟨(hCost.2.2 i hi j).1.trans (Real.exp_le_exp.mpr (le_max_left _ _)),
      (hCost.2.2 i hi j).2.trans (Real.exp_le_exp.mpr (le_max_left _ _))⟩

end ChaplyginBlowup.Acoustic
