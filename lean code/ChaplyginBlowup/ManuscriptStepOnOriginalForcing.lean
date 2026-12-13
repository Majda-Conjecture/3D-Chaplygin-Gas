import ChaplyginBlowup.ManuscriptOriginalForceJets
import ChaplyginBlowup.ManuscriptRecursionPredecessor

/-! Write both forcing terms of the single-step inequality as angular
Fourier norms of the original weighted joint spacetime source. -/

noncomputable section
open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The two Fourier families in (3.74) represent the same source at the
new order and the fixed low order. The two solution norms come from the
same readout and its value at the lower order agrees with the predecessor. -/
theorem SameSolutionManuscriptRecursion.step_on_original_fourier_force
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {Fjac : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β Fjac} {Y : AcousticDriveSolution T hT c v f K}
    {P : ℝ} {d b m : ℕ} {src : List Space → TimeL2 T EnergySpace}
    {B : List Space → Trace T EnergySpace} {Γ : List Space → Trace T (HilbertSpatialL2 ℝ)}
    {E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)}
    (h : SameSolutionManuscriptRecursion J Y P d b m src B Γ E)
    (D : SlabEnergy T) (hSrc : HasTimeL2SpatialWeakDerivativesTo m src)
    (hD : src [] = productL2Slices (μ := timeMeasure T) (ν := (volume : Measure Space)) D)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0) {n : ℕ} (hbn : b ≤ n) (hnm : n < m)
    (prev : PhysicalInverseSpatialReadout J Y n) :
    ∃ (top : PhysicalInverseSpatialReadout J Y (n+1))
      (H L : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2),
      (∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsAngularWeightedTransform (n+1:ℕ) 1
        (physicalForceComponent D i t) (H i t)) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsAngularWeightedTransform b 1
        (physicalForceComponent D i t) (L i t)) ∧
      top.manuscriptSize n = prev.manuscriptSize n ∧
      top.manuscriptSize (n+1) ≤ P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4)*
        (Real.sqrt (∑ i, ‖H i‖^2)+top.manuscriptSize n+
          manuscriptBackgroundSobolevNorm (n+1) B Γ E*Real.sqrt (∑ i, ‖L i‖^2)) := by
  obtain ⟨top,hPrev,hStep⟩ := h.step_on_same_readout hc hbn hnm prev
  obtain ⟨H,hH,hHnorm⟩ := exists_angular_norm_of_original_force (n+1) D src
    (fun l e hl => hSrc l e (hl.trans_le hnm)) hD
  obtain ⟨L,hL,hLnorm⟩ := exists_angular_norm_of_original_force b D src
    (fun l e hl => hSrc l e (hl.trans_le (hbn.trans hnm.le))) hD
  exact ⟨top,H,L,hH,hL,hPrev,by simpa only [hHnorm,hLnorm] using hStep⟩

end ChaplyginBlowup.Acoustic
