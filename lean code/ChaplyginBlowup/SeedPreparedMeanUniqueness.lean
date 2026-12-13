import ChaplyginBlowup.SeedPreparedSpatialConeCoefficient
import ChaplyginBlowup.SeedMeanPhysicalReflection

/-! Identify two smooth physical means with the same data and forcing,
including both endpoint traces, on the actual prepared background. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

set_option maxHeartbeats 5000000 in
theorem seedSoundMean_eqOn_of_same_data {T : ℝ} (hT : 0 < T)
    {W U V F : SpaceTime → SoundState} (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre)) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ V S →
    (∀ (t : I) x, soundFibreEquiv (W (t,x)) = soundRest+Z [] t x) →
    (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
    EqOn (soundJetLinearizationWithin S W U) F S →
    EqOn (soundJetLinearizationWithin S W V) F S → (∀ x, U (0,x) = V (0,x)) → EqOn U V S := by
  intro I S hW hU hV hRead hSpace hEqU hEqV hInit
  let B := ‖soundRest‖+‖Z []‖
  have hBn : 0 ≤ B := add_nonneg (norm_nonneg soundRest) (norm_nonneg (Z []))
  let K := ∑ i : Fin 3, ‖Z [i]‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => norm_nonneg (Z [i])
  have hSpeed (z : SpaceTime) (hz : z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space)) :
      ‖(W z).fst‖+|(W z).snd| ≤ 2*B := by
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    let w := soundFibreEquiv (W z)
    have hn : ‖w‖ ≤ B := by
      rw [show w = soundRest+Z [] t z.2 from hRead t z.2]
      exact (norm_add_le _ _).trans (add_le_add (le_refl ‖soundRest‖) (((Z [] t).norm_coe_le_norm z.2).trans
        ((Z []).norm_coe_le_norm t)))
    have hs : ‖w.snd‖ ≤ ‖w‖ := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) w
    have hc : ‖w.fst‖ ≤ ‖w‖ := WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) w
    change ‖w.snd‖+‖w.fst‖ ≤ 2*B
    linarith only [hs,hc,hn]
  exact seedMean_eqOn_of_sameCauchyProblem hT (mul_nonneg (by norm_num) hBn) hK
    hW hU hV hEqU hEqV hInit hSpeed (preparedTrace_spatialConeCoefficient Z hW hRead hSpace)

end ChaplyginBlowup.Seed
