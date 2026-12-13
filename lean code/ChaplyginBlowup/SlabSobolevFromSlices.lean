import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! Spatial estimates that hold almost everywhere in time for the same physical field
give estimates in the Bochner Sobolev norm. No time regularity of the input is needed. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- A weak spatial derivative is measurable in time when the undifferentiated field is. -/
private theorem aestronglyMeasurable_of_sliceDerivative {T : ℝ} {e : Space}
    {f g : ℝ → SpatialL2} (hf : AEStronglyMeasurable f (timeMeasure T))
    (hg : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (f t) (g t)) :
    AEStronglyMeasurable g (timeMeasure T) := by
  let W (n : ℕ) (t : ℝ) := spatialDifference e (differenceStep n) (f t)
  have hW (n : ℕ) : AEStronglyMeasurable (W n) (timeMeasure T) := by
    let A := translateSpatialL2 (E := Space) (differenceStep n • e)
    exact ((A.continuous.comp_aestronglyMeasurable hf).sub hf).const_smul ((differenceStep n)⁻¹)
  apply aestronglyMeasurable_of_tendsto_ae atTop hW
  have hs : Tendsto differenceStep atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => (differenceStep_pos n).ne')⟩
  filter_upwards [hg] with t ht
  have h : Tendsto (fun s => spatialDifference e s (f t)) (𝓝[≠] (0:ℝ)) (𝓝 (g t)) := by
    simpa only [zero_add,zero_smul,translateSpatialL2_zero,spatialDifference] using
      (ht.hasDerivAt_translate 0).tendsto_slope_zero
  exact h.comp hs

set_option maxHeartbeats 3000000 in
/-- Reconstruct genuine slab derivatives from spatial slice estimates for one L² field.
The two scalar majorants are in time L² and may depend on the given source. -/
theorem exists_slabSobolev_of_slice_word_estimates {T : ℝ} {b m : ℕ} (hb : b ≤ m)
    (Y : TimeL2 T SpatialL2) (L H : TimeL2 T ℝ)
    (hSlice : ∀ᵐ t ∂timeMeasure T, ∃ V : List Space → SpatialL2,
      V [] = Y t ∧ HasSpatialWeakDerivativesTo m V ∧
      (∀ I : List (Fin 3), I.length ≤ b → ‖V (I.map axis)‖ ≤ L t) ∧
      (∀ I : List (Fin 3), I.length ≤ m → ‖V (I.map axis)‖ ≤ H t)) :
    ∃ U : List Space → spaceFirstL2 T, U [] = slabSpatialSlices T Y ∧
      HasSpatialWeakDerivativesTo m U ∧
      labelTimeSobolevNorm U b ≤ (2:ℝ)^b*‖L‖ ∧ labelTimeSobolevNorm U m ≤ (2:ℝ)^m*‖H‖ := by
  classical
  let Good (t : ℝ) (V : List Space → SpatialL2) := V [] = Y t ∧ HasSpatialWeakDerivativesTo m V ∧
    (∀ I : List (Fin 3), I.length ≤ b → ‖V (I.map axis)‖ ≤ L t) ∧
    (∀ I : List (Fin 3), I.length ≤ m → ‖V (I.map axis)‖ ≤ H t)
  let V (t : ℝ) := if h : ∃ v, Good t v then Classical.choose h else (0 : List Space → SpatialL2)
  have hv : ∀ᵐ t ∂timeMeasure T, Good t (V t) := hSlice.mono (fun t h => by
    change Good t (if h : ∃ v, Good t v then Classical.choose h else 0)
    rw [dif_pos h]
    exact Classical.choose_spec h)
  let v (i : List (Fin 3)) (t : ℝ) := V t (i.map axis)
  have hMeas (i : List (Fin 3)) (hi : i.length ≤ m) :
      AEStronglyMeasurable (v i) (timeMeasure T) := by
    induction i with
    | nil => exact (Lp.aestronglyMeasurable Y).congr (hv.mono (fun _ h => h.1.symm))
    | cons k i ih =>
      have hlen : i.length < m := Nat.lt_of_succ_le hi
      apply aestronglyMeasurable_of_sliceDerivative (e := axis k) (ih hlen.le)
      exact hv.mono (fun t ht => ht.2.1 (i.map axis) (axis k) (by simpa only [List.length_map] using hlen))
  have hLp (i : List (Fin 3)) (hi : i.length ≤ m) : MemLp (v i) 2 (timeMeasure T) :=
    (Lp.memLp H).mono' (hMeas i hi) (hv.mono fun t h => h.2.2.2 i hi)
  let w (i : List (Fin 3)) : TimeL2 T SpatialL2 :=
    if h : i.length ≤ m then (hLp i h).toLp (v i) else 0
  have hrep : ∀ᵐ t ∂timeMeasure T, ∀ i : List (Fin 3), i.length ≤ m → w i t = v i t := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i.length ≤ m
    · exact ((hLp i hi).coeFn_toLp).mono fun t ht _ => by simpa only [w,dif_pos hi] using ht
    · exact Eventually.of_forall (fun t h => (hi h).elim)
  let D (l : List Space) := coordinateJetEvaluation l w
  let U (l : List Space) := slabSpatialSlices T (D l)
  have hAxes : ∀ᵐ t ∂timeMeasure T, ∀ (i : List (Fin 3)), i.length < m → ∀ k,
      IsSpatialWeakDerivative (axis k) (w i t) (w (k::i) t) := by
    filter_upwards [hrep,hv] with t ht hs
    intro i hi k
    rw [ht i hi.le,ht (k::i) (Nat.succ_le_of_lt hi)]
    exact hs.2.1 (i.map axis) (axis k) (by simpa only [List.length_map] using hi)
  have hBase : D [] = Y := by
    apply Lp.ext
    filter_upwards [hrep,hv] with t ht h
    exact (ht [] (Nat.zero_le _)).trans h.1
  have hBound (k : ℕ) (hk : k ≤ m) (g : TimeL2 T ℝ)
      (hg : ∀ᵐ t ∂timeMeasure T, ∀ i : List (Fin 3), i.length ≤ k → ‖v i t‖ ≤ g t) :
      labelTimeSobolevNorm U k ≤ (2:ℝ)^k*‖g‖ := by
    apply labelTimeSobolevNorm_le_of_wordMaximum U k (norm_nonneg _)
    intro j hj
    apply Finset.sup'_le
    intro i _
    let l := List.ofFn i
    have hlen : l.length = j := List.length_ofFn
    change ‖slabSpatialSlices T (coordinateJetEvaluation (l.map axis) w)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,coordinateJetEvaluation_map_axis]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hrep,hg] with t ht hs
    rw [ht l (hlen.symm ▸ hj.trans hk)]
    exact (hs l (hlen.symm ▸ hj)).trans (Real.le_norm_self _)
  exact ⟨U,congrArg (slabSpatialSlices T) hBase,fun l e hl => isSpatialWeakDerivative_slabSpatialSlices
    (coordinateJetEvaluation_timeL2_finiteWeakDerivative w hAxes l hl e),
    hBound b hb L (hv.mono (fun _ h => h.2.2.1)),hBound m le_rfl H (hv.mono fun _ h => h.2.2.2)⟩

end ChaplyginBlowup.Acoustic
