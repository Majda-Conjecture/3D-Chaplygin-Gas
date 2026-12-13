import ChaplyginBlowup.SoundProfileClosedCostInduction

/-! A closed inverse representative changes neither the actual finite
profile functions nor their cancellation on the physical time interval. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Acoustic

theorem soundProfileCoefficient_eq_of_background_eventuallyEq
    {N k : ℕ} {old old' : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {V : ℕ → SoundProfile} {w : SpaceTime × ℝ}
    (same : old =ᶠ[𝓝 w.1] old') :
    soundProfileCoefficient N k old φ V w = soundProfileCoefficient N k old' φ V w := by
  simp only [soundProfileCoefficient,profileLinearized,same.eq_of_nhds,same.fderiv_eq]

/-- Closed agreement only changes the background and the label map.
The mean and oscillating functions, all caps and all grades are retained. -/
def ClosedSoundProfilePrefix.of_closed_identification
    {T a R : ℝ} {N n : ℕ} {X X' normal : SpaceTime → Space} {K : Set Space}
    {old old' : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading)
    (sameX : EqOn X' X (Icc 0 T ×ˢ (univ : Set Space)))
    (sameOld : EqOn old' old (Icc 0 T ×ˢ (univ : Set Space))) :
    ClosedSoundProfilePrefix T a R N n X' normal K old' φ amp leading := by
  refine { P with oscillation_support := ?_, coefficients_zero := ?_ }
  · exact fun i hi t y hy β => (congrArg (fun x => P.oscillation i ((t,x),β))
      (sameX (show ((t:ℝ),y) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩))).trans
        (P.oscillation_support i hi t y hy β)
  · refine fun j hj w hw => (soundProfileCoefficient_eq_of_background_eventuallyEq ?_).trans
      (P.coefficients_zero j hj hw)
    exact Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.1)
      (fun _ hq => sameOld ⟨Ioo_subset_Icc_self hq.1,hq.2⟩)

/-- The common prefix and both logarithmic budgets survive identification
with the original parent, without reselecting any mean or oscillation. -/
theorem ClosedSoundProfilePrefix.exists_same_profiles_on_closed_identification
    {T a R : ℝ} {N n : ℕ} {X X' normal : SpaceTime → Space} {K : Set Space}
    {old old' : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading)
    (sameX : EqOn X' X (Icc 0 T ×ˢ (univ : Set Space)))
    (sameOld : EqOn old' old (Icc 0 T ×ˢ (univ : Set Space))) :
    ∃ Q : ClosedSoundProfilePrefix T a R N n X' normal K old' φ amp leading,
      Q.mean = P.mean ∧ Q.oscillation = P.oscillation ∧ Q.A = P.A ∧ Q.r = P.r ∧
      Q.meanCap = P.meanCap ∧ Q.oscillationCap = P.oscillationCap ∧
      ∀ U UA, Q.CommonCostBound U UA ↔ P.CommonCostBound U UA := by
  exact ⟨P.of_closed_identification sameX sameOld,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => Iff.rfl⟩

end ChaplyginBlowup.Acoustic
