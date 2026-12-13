import ChaplyginBlowup.AcousticOriginalFiniteInverseFromBase

/-! Identify the lower-order norm of a new readout with the prescribed
predecessor of the same original solution. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- Return the single-step estimate using the two manuscript norms of
the new readout, together with its equality to the given predecessor. -/
theorem SameSolutionManuscriptRecursion.step_on_same_readout
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {Fjac : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β Fjac} {Y : AcousticDriveSolution T hT c v f K}
    {P : ℝ} {d b m : ℕ} {Fext : List Space → TimeL2 T EnergySpace}
    {B : List Space → Trace T EnergySpace} {Γ : List Space → Trace T (HilbertSpatialL2 ℝ)}
    {E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)}
    (h : SameSolutionManuscriptRecursion J Y P d b m Fext B Γ E)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0) {n : ℕ} (hbn : b ≤ n) (hnm : n < m)
    (prev : PhysicalInverseSpatialReadout J Y n) :
    ∃ top : PhysicalInverseSpatialReadout J Y (n+1),
      top.manuscriptSize n = prev.manuscriptSize n ∧
      top.manuscriptSize (n+1) ≤ P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4) *
        (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm Fext (n+1)+
          top.manuscriptSize n+manuscriptBackgroundSobolevNorm (n+1) B Γ E*
            (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm Fext b)) := by
  obtain ⟨top,hTop⟩ := h n hbn hnm prev
  have hPred := top.manuscriptSize_eq prev (Nat.le_succ n) le_rfl hc
  exact ⟨top,hPred,by simpa only [hPred] using hTop⟩

end ChaplyginBlowup.Acoustic
