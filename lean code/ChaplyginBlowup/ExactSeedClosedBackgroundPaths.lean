import ChaplyginBlowup.OuterExactSeedWeightedStateFromGraph
import ChaplyginBlowup.ClosedSoundNewtonBackground

/-! Read the actual seed's closed Sobolev time layers from its own
Newton sum. No independent background path is assumed. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Newton

/-- The original weighted Newton trace produces unweighted value,
rate and acceleration paths for the very same exact seed. -/
theorem ExactSeedNewtonGraph.closed_sound_time_layers
    {T freq R G : ℝ} {N b : ℕ} {U : SpaceTime → SoundState} {f : Flow}
    (graph : ExactSeedNewtonGraph T freq R G N b U f) (hG : 1 ≤ G) :
    ∃ V : Fin 3 → List Space → Trace T EnergySpace,
      (∀ i n t, HasSpatialWeakDerivativesTo n (fun w => V i w t)) ∧
      (∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension graph.entry.time_pos.le (V i.castSucc w))
        (V i.succ w t) (Icc 0 T) t) ∧
      ∀ t : Icc (0:ℝ) T, (V 0 [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => flowSoundField f (t,x) := by
  let entry := graph.entry
  let p := zero_lt_one.trans_le entry.frequency_lower
  have hBase := le_self_add.trans entry.budget
  have hOne : Real.exp (-graph.γ*G) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr graph.trialExponentPos.le) (zero_le_one.trans hG))
  have hCorrection := graph.correction_le.trans
    ((ENNReal.ofReal_le_ofReal hOne).trans_eq ENNReal.ofReal_one)
  have total := scaledSoundNewtonTotalGauge_le entry.time_pos p hG
    (by norm_num : (0:ℝ) ≤ 2) b entry.base graph.correction hBase hCorrection
  obtain ⟨W,hW,hWeak,hTime⟩ := exists_allOrderTimeLayers_of_finiteCorrectionCarlemanNorm
    entry.time_pos p b (entry.base+graph.correction) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top total)
  obtain ⟨V,hV,hVRep,hVTime,_⟩ := exists_unweightedSoundTimeLayers entry.time_pos.le
    (by norm_num : (0:ℝ) ≤ 5/4) (by norm_num) entry.radius_lower 2 W hWeak hTime
  refine ⟨V,hV,hVTime,?_⟩
  intro t
  have hRead := hVRep 0 t
  rw [hW] at hRead
  filter_upwards [hRead,graph.closedTrace t] with x hx hTrace
  change (scaledSlabSobolevBaseTrace (E := AcousticFibre) entry.time_pos.le p 2 b
    (entry.base+graph.correction) t) x = conjugatingWeight (5/4) R x • flowSoundField f (t,x) at hTrace
  simpa only [hTrace,inv_smul_smul₀ (conjugatingWeight_pos (5/4) R x).ne'] using hx

/-- Both original physical fields of the same Newton seed have the
closed-time Sobolev paths consumed by the all-order inverse. -/
theorem ExactSeedNewtonGraph.closed_background_paths
    {T freq R G : ℝ} {N b : ℕ} {U : SpaceTime → SoundState} {f : Flow}
    (graph : ExactSeedNewtonGraph T freq R G N b U f) (hG : 1 ≤ G) :
    Nonempty (ClosedBackgroundSobolevPath graph.entry.time_pos
      (fun z : SpaceTime => (f.ρ z.1 z.2)⁻¹) 1) ∧
    Nonempty (ClosedBackgroundSobolevPath graph.entry.time_pos (Function.uncurry f.v) 0) := by
  obtain ⟨V,weak,time,rep⟩ := graph.closed_sound_time_layers hG
  exact exists_closedBackgroundSobolevPaths_of_soundTimeLayers graph.entry.time_pos
    (Function.uncurry f.v) (fun z : SpaceTime => (f.ρ z.1 z.2)⁻¹) V weak time rep

end ChaplyginBlowup.Seed
