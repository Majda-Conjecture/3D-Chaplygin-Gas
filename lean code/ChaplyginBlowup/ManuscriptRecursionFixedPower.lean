import ChaplyginBlowup.AcousticOriginalFiniteInverseFromBase

/-! A fixed increase of the low-order parameter changes only the fixed
exponent in the manuscript recurrence. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem manuscript_cost_of_parameter_power {P x : ℝ} (hP : 0 ≤ P) (hx : 0 ≤ x)
    {k : ℕ} (hk : 1 ≤ k) (d i : ℕ) :
    (P^k)^(d*i)*Real.exp ((d:ℝ)*x) ≤ P^((k*d)*i)*Real.exp (((k*d:ℕ):ℝ)*x) := by
  rw [← pow_mul,← Nat.mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hP _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ hx
  exact_mod_cast Nat.le_mul_of_pos_left d hk

/-- The same solution and source satisfy the recurrence with the
original P after absorbing a fixed power in its exponent. -/
theorem SameSolutionManuscriptRecursion.of_parameter_power
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {Fjac : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β Fjac} {Y : AcousticDriveSolution T hT c v f K}
    {P : ℝ} {d b m k : ℕ} {Fext : List Space → TimeL2 T EnergySpace}
    {B : List Space → Trace T EnergySpace} {Γ : List Space → Trace T (HilbertSpatialL2 ℝ)}
    {E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)}
    (h : SameSolutionManuscriptRecursion J Y (P^k) d b m Fext B Γ E)
    (hP : 0 ≤ P) (hk : 1 ≤ k) :
    SameSolutionManuscriptRecursion J Y P (k*d) b m Fext B Γ E := by
  intro n hbn hnm prev
  obtain ⟨top,hStep⟩ := h n hbn hnm prev
  have hPrev : 0 ≤ prev.manuscriptSize n := mul_nonneg Sobolev.angularFourierFactor_pos.le
    (weightedInversePhysicalSobolevNorm_nonneg hT.le n prev.velocity prev.acoustic prev.rate prev.displacement)
  have hBg : 0 ≤ manuscriptBackgroundSobolevNorm (n+1) B Γ E := by
    unfold manuscriptBackgroundSobolevNorm
    positivity
  have hSource (s : ℕ) := mul_nonneg Sobolev.angularFourierFactor_pos.le
    (weightedInverseSourceSobolevNorm_nonneg Fext s)
  refine ⟨top,hStep.trans (mul_le_mul_of_nonneg_right
    (manuscript_cost_of_parameter_power hP (x := ((n:ℝ)+2)^4) (by positivity) hk d (n+2)) ?_)⟩
  exact add_nonneg (add_nonneg (hSource _) hPrev) (mul_nonneg hBg (hSource _))

end ChaplyginBlowup.Acoustic
