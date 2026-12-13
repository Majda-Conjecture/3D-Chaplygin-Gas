import ChaplyginBlowup.ConjugatingWeightReciprocalTrace

/-! The unweighted background derivatives in the spatial inverse are
read from the same weighted physical background, with no derivative loss. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem norm_physicalTraceSize_le_of_conjugatingWeight
    {T a R : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (U Z : List Space → Trace T EnergySpace)
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t))
    (hZ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => Z w t))
    (hSame : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => (conjugatingWeight a R x)⁻¹ • Z [] t x) :
    ∀ n, ‖spatialSobolevTraceSize U n‖ ≤
      (2:ℝ)^(2*n)*(2:ℝ)^(4*(n+1)^3)*‖spatialSobolevTraceSize Z n‖ := by
  obtain ⟨W,hW,hRep,hBound⟩ := exists_conjugatingWeight_reciprocal_sobolevTrace hT ha ha' hR Z hZ
  have hBase (t : Icc (0:ℝ) T) : U [] t = W [] t :=
    Lp.ext ((hSame t).trans (hRep t).symm)
  have hAll : U = W := by
    funext w
    apply ContinuousMap.ext
    intro t
    exact (hU w.length t).eq_of_base (hW w.length t) (hBase t) w le_rfl le_rfl
  rw [hAll]
  exact hBound

end ChaplyginBlowup.Acoustic
