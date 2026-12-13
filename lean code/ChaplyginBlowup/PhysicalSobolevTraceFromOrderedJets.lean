import ChaplyginBlowup.PhysicalSobolevOrderedWordJet
import ChaplyginBlowup.SoundProfileMeanInverseBaseBudget

/-! A continuous trace of the same actual force reads its spatial
budget from the ordered jet estimates at each closed time. This supplies
the time-integrated source of the physical inverse without a new field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev DerivativeWeight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12800000 in
theorem norm_spatialSobolevTraceSize_le_of_orderedJetBounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T a r Fcap : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) (hFcap : 0 ≤ Fcap)
    (m : ℕ) (U : List Space → Trace T (HilbertSpatialL2 E)) (f : Icc (0:ℝ) T → Space → E)
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hRead : ∀ t, (U [] t : Space → E) =ᵐ[volume] f t)
    (hJet : ∀ t j, j ≤ m →
      let J := fun x => orderedWordJet axis (f t) x j
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ Fcap*weight j a r) :
    ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*(Fcap*weight m a r) := by
  have hW : 0 ≤ weight m a r := by unfold weight; positivity
  apply spatialSobolevTraceSize_le_of_wordBounds m U (mul_nonneg hFcap hW)
  intro j hj w
  apply (ContinuousMap.norm_le _ (mul_nonneg hFcap hW)).mpr
  intro t
  let P : FiniteL2Array (Fin j → Fin 3) E →L[ℝ] E := PiLp.proj 2 (fun _ : Fin j → Fin 3 => E) w
  let J := fun x => orderedWordJet axis (f t) x j
  let D := orderedDerivative ((List.ofFn w).map axis) (f t)
  have hD : D = P ∘ J := by
    funext x
    change orderedDerivative ((List.ofFn w).map axis) (f t) x = orderedDerivative (List.ofFn (axis ∘ w)) (f t) x
    rw [List.map_ofFn]
  have he : (U ((List.ofFn w).map axis) t : Space → E) =ᵐ[volume] D :=
    (hU t).ae_eq_orderedDerivative_of_smoothBase (hf t) (hRead t) ((List.ofFn w).map axis) (by simpa using hj)
  obtain ⟨hLp,hBound⟩ := hJet t j hj
  have hDO : MemLp D 2 volume := hD.symm ▸ P.comp_memLp' hLp
  have hNorm : ‖U ((List.ofFn w).map axis) t‖ = lpNorm D 2 volume := by
    rw [← toReal_eLpNorm hDO.aestronglyMeasurable,← eLpNorm_congr_ae he,← Lp.norm_def]
  have hPt (x : Space) : ‖D x‖ ≤ ‖J x‖ := by
    rw [hD]
    change ‖J x w‖ ≤ ‖J x‖
    exact PiLp.norm_apply_le (J x) w
  have hL := lpNorm_mono_real hLp.norm hPt
  rw [lpNorm_norm hLp.aestronglyMeasurable] at hL
  rw [hNorm]
  exact hL.trans (hBound.trans (mul_le_mul_of_nonneg_left (weight_mono_order ha hr hj) hFcap))

end ChaplyginBlowup.Acoustic
