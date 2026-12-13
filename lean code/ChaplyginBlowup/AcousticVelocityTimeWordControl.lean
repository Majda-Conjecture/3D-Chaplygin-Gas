import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.SpatialWordTimeControl
import ChaplyginBlowup.AcousticOriginalTraceOrderReadout

/-! The velocity words used by the pressure commutator carry the actual
continuous velocity trace into the acoustic fibre. -/

noncomputable section
open Set Filter MeasureTheory

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

/-- Placing the recovered velocity in the vector component, then taking
its time `L²` representative, pays just `√T` and the coordinate word count. -/
theorem timeSpatialWordControl_of_velocityTrace {T : ℝ} (hT : 0 ≤ T)
    (U : List Space → Trace T SpatialL2) (k : ℕ) :
    let I := Icc (0:ℝ) T
    let U₁ (l : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U l)
    ‖timeSpatialWordControl (fun l => traceToLp hT (U₁ l)) k‖ ≤
      (3:ℝ)^(k+1)*(Real.sqrt T*‖spatialSobolevTraceSize U k‖) := by
  intro I U₁
  let L : Trace T EnergySpace →L[ℝ] TimeL2 T EnergySpace := traceToLp hT
  have hL : ‖L‖ ≤ Real.sqrt T := by
    unfold L traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  apply norm_timeSpatialWordControl_le_of_wordNorm _ _ (by positivity)
  intro j hj i
  let l := (List.ofFn i).map axis
  have hU₁ : ‖U₁ l‖ ≤ ‖U l‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖acousticVectorInsert (U l t)‖ ≤ _
    exact (acousticVectorInsert.le_of_opNorm_le acousticVectorInsert_norm_le _).trans (by
      simpa only [one_mul] using (U l).norm_coe_le_norm t)
  exact (L.le_of_opNorm_le hL (U₁ l)).trans (mul_le_mul_of_nonneg_left
    (hU₁.trans (norm_coordinate_traceWord_le_sobolevTraceSize U hj i)) (Real.sqrt_nonneg _))

/-- At either shared order, the genuine velocity contribution to the
acoustic pressure source uses the same previously estimated Jacobi velocity. -/
theorem PhysicalInverseSpatialReadout.velocityTimeWordControl_le_of_original_trace
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β F} {Y : AcousticDriveSolution T hT c v f K}
    {n m k : ℕ} (Q : PhysicalInverseSpatialReadout J Y n) (hm : k ≤ m) (hn : k ≤ n)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le (U []) t x = J.velocity (t,x)) :
    let I := Icc (0:ℝ) T
    let U₁ (l : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U l)
    ‖timeSpatialWordControl (fun l => traceToLp hT.le (U₁ l)) k‖ ≤
      (3:ℝ)^(k+1)*(Real.sqrt T*((2:ℝ)^k*Q.sobolevSize k)) := by
  exact (timeSpatialWordControl_of_velocityTrace hT.le U k).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Q.velocity_norm_le_of_original_trace hm hn U hU hU₀) (Real.sqrt_nonneg _)) (by positivity))

end ChaplyginBlowup.Acoustic
