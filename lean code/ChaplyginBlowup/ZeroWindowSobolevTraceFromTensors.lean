import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.CoordinateJetNorm

/-! At the first outer step the old time window is the singleton {0}.
Use the actual smooth initial field to obtain its constant, weakly
differentiated Sobolev trace on that window. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

theorem exists_zeroWindow_spatialTrace_of_tensorBounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (cap : ℕ → ℝ)
    (bounds : ∀ k, 0 ≤ cap k ∧ eLpNorm (iteratedFDeriv ℝ k f) 2 volume ≤ ENNReal.ofReal (cap k)) :
    ∃ U : List Space → Trace 0 (HilbertSpatialL2 E),
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t)) ∧
      (∀ t, (U [] t : Space → E) =ᵐ[volume] f) ∧
      ∀ m B, (∀ k ≤ m, cap k ≤ B) → ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*B := by
  have coord (l : List (Fin 3)) : MemLp (orderedDerivative (l.map axis) f) 2 volume ∧
      eLpNorm (orderedDerivative (l.map axis) f) 2 volume ≤ ENNReal.ofReal (cap l.length) := by
    have point (x : Space) :
        ‖orderedDerivative (l.map axis) f x‖ ≤ ‖iteratedFDeriv ℝ l.length f x‖ := by
      simpa only [List.ofFn_get,coordinateJet] using norm_coordinateJet_le_iteratedFDeriv hf l.length l.get x
    have lim := (eLpNorm_mono_ae (Eventually.of_forall point)).trans (bounds l.length).2
    have hs := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (l.map axis) hf.contDiffOn)
    exact ⟨⟨hs.continuous.aestronglyMeasurable,lim.trans_lt ENNReal.ofReal_lt_top⟩,lim⟩
  have all (l : List Space) : MemLp (orderedDerivative l f) 2 (volume : Measure Space) :=
    orderedDerivative_memLp_of_spatial_coordinates hf (fun w _ => (coord w).1) l le_rfl
  let V (l : List Space) : HilbertSpatialL2 E := (all l).toLp _
  let U (l : List Space) : Trace 0 (HilbertSpatialL2 E) := ContinuousMap.const _ (V l)
  have rep (l : List Space) : (V l : Space → E) =ᵐ[volume] orderedDerivative l f := (all l).coeFn_toLp
  refine ⟨U,?_,fun _ => rep [],?_⟩
  · intro k t l e hl
    have smooth := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
    exact isSpatialWeakDerivative_toLp_of_differentiable (smooth.differentiable (by simp)) e
      (all l) (all (e::l))
  · intro m B hB
    have B0 := (bounds 0).1.trans (hB 0 (Nat.zero_le _))
    refine spatialSobolevTraceSize_le_of_wordBounds m U B0 fun k hk w => ?_
    apply (ContinuousMap.norm_le _ B0).mpr
    intro t
    let l := List.ofFn w
    have hl : l.length = k := List.length_ofFn
    change ‖V (l.map axis)‖ ≤ B
    rw [Lp.norm_def,eLpNorm_congr_ae (rep (l.map axis))]
    rw [← ENNReal.toReal_ofReal B0]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((coord l).2.trans (ENNReal.ofReal_le_ofReal (hB l.length (hl ▸ hk))))

end ChaplyginBlowup.Acoustic
