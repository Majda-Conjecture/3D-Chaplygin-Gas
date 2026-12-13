import ChaplyginBlowup.AcousticFiniteRegularisedEnergy
import ChaplyginBlowup.FiniteCoordinateWeakJets
import ChaplyginBlowup.FiniteTimeSobolevSourceApproximation
import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! Connect the original time L² acoustic source to the continuous forcing
of the finite Friedrichs trajectories. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Approximate a time L² source while preserving its actual finite spatial
derivatives. The uniform bound and convergence use the original time L²
norm of each coordinate word. -/
theorem exists_acousticFinite_timeSourceApproximation {T : ℝ} (m : ℕ)
    (src : List Space → TimeL2 T EnergySpace) (hs : HasTimeL2SpatialWeakDerivativesTo m src) :
    ∃ (F : ℕ → List Space → ℝ → EnergySpace)
      (hFc : ∀ n (a : AcousticCoordinateWord m), ContinuousOn (F n a.directions) (Icc 0 T)),
      (∀ n t, HasSpatialWeakDerivativesTo m (fun l => F n l t)) ∧
      (∀ a : AcousticCoordinateWord m,
        Tendsto (fun n => continuousTimeL2 (hFc n a)) atTop (𝓝 (src a.directions))) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n, (∑ a : AcousticCoordinateWord m, ‖continuousTimeL2 (hFc n a)‖) ≤ M := by
  let W := AcousticCoordinateWord m
  obtain ⟨G,hGc,hGw,hGL⟩ := exists_continuousTimeSpatialJet_approximation m
    (fun w => src (w.map axis)) hs.coordinateSlices
  let F (n : ℕ) (l : List Space) (t : ℝ) := coordinateJetEvaluation l (fun w => G n w t)
  have hRep (n : ℕ) (a : W) (t : ℝ) : F n a.directions t = G n (List.ofFn a.2) t :=
    coordinateJetEvaluation_map_axis _ _
  have hFc (n : ℕ) (a : W) : ContinuousOn (F n a.directions) (Icc 0 T) :=
    (hGc n (List.ofFn a.2)).congr fun t _ => hRep n a t
  have hLim (a : W) : Tendsto (fun n => continuousTimeL2 (hFc n a)) atTop (𝓝 (src a.directions)) := by
    have h := hGL (List.ofFn a.2) (by simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt)
    refine h.congr' (Eventually.of_forall fun n => Lp.ext ?_)
    filter_upwards [continuousTimeL2_ae (hFc n a),continuousTimeL2_ae (hGc n (List.ofFn a.2))]
      with t h₁ h₂
    exact h₂.trans ((hRep n a t).symm.trans h₁.symm)
  refine ⟨F,hFc,?_,hLim,?_⟩
  · intro n t l e hl
    exact coordinateJetEvaluation_weakDerivative_of_length (fun w => G n w t) l e
      (fun w hw i => hGw n t w (hw.trans_lt hl) i)
  · have hBound (a : W) := (Metric.isBounded_range_of_tendsto _ (hLim a)).exists_norm_le
    choose b hb using hBound
    refine ⟨∑ a : W, max (b a) 0,sum_nonneg (fun _ _ => le_max_right _ _),?_⟩
    intro n
    exact sum_le_sum fun a _ => (hb a _ (mem_range_self n)).trans (le_max_left _ _)

end ChaplyginBlowup.Acoustic
