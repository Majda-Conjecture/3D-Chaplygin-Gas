import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.SoundConservativeSpatialTraceRate
import ChaplyginBlowup.OrderedWordCommutatorIdentity

/-! The order-zero-time weighted estimate for the actual mean starts
with the same spatial Sobolev trace supplied by the all-space inverse.
Summing the coordinate energies does not enlarge the derivative weight. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10500000 in
theorem memLp_and_lpNorm_orderedWordJet_le_spatialSobolevTraceSize
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (U : List Space → Trace T (HilbertSpatialL2 E)) (m : ℕ)
    (t : Icc (0:ℝ) T) (u : Space → E) (hu : ContDiff ℝ ∞ u)
    (hU : HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hRep : (U [] t : Space → E) =ᵐ[volume] u) :
    let J := fun x => orderedWordJet axis u x m
    MemLp J 2 volume ∧ lpNorm J 2 volume ≤ ‖spatialSobolevTraceSize U m‖ := by
  intro J
  let D (w : Fin m → Fin 3) := orderedDerivative (List.ofFn (axis ∘ w)) u
  have hCont (w : Fin m → Fin 3) : Continuous (D w) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hu.contDiffOn)).continuous
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → Fin 3 => E)).symm
  have hJ : Continuous J := L.continuous.comp (continuous_pi hCont)
  have hEq (w : Fin m → Fin 3) : (U ((List.ofFn w).map axis) t : Space → E) =ᵐ[volume] D w := by
    simpa only [D,List.map_ofFn] using hU.ae_eq_orderedDerivative_of_smoothBase hu hRep
      ((List.ofFn w).map axis) (by simp)
  have hMem (w : Fin m → Fin 3) : MemLp (D w) 2 volume :=
    (memLp_congr_ae (hEq w)).mp (Lp.memLp _)
  have hD (w : Fin m → Fin 3) : Integrable (fun x => ‖D w x‖^2) (volume : Measure Space) :=
    (memLp_two_iff_integrable_sq_norm (hMem w).aestronglyMeasurable).mp (hMem w)
  have hNorm (x : Space) : ‖J x‖^2 = ∑ w, ‖D w x‖^2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin m → Fin 3 => E) (J x)
  have hL : MemLp J 2 volume := (memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable).mpr (by
    simp_rw [hNorm]
    exact integrable_finsetSum _ fun w _ => hD w)
  have hSize (w : Fin m → Fin 3) : lpNorm (D w) 2 volume = ‖U ((List.ofFn w).map axis) t‖ := by
    rw [← toReal_eLpNorm (hMem w).aestronglyMeasurable,← eLpNorm_congr_ae (hEq w),← Lp.norm_def]
  have hEnergy : (lpNorm J 2 volume)^2 = ∑ w : Fin m → Fin 3, ‖U ((List.ofFn w).map axis) t‖^2 := calc
    _ = ∫ x, ‖J x‖^2 := LocalHarmonic.lpNorm_sq_eq_integral_norm_sq J hL
    _ = ∫ x, ∑ w, ‖D w x‖^2 := integral_congr_ae (Eventually.of_forall hNorm)
    _ = ∑ w, ∫ x, ‖D w x‖^2 := integral_finsetSum _ fun w _ => hD w
    _ = _ := sum_congr rfl fun w _ => by
      rw [← LocalHarmonic.lpNorm_sq_eq_integral_norm_sq (D w) (hMem w),hSize]
  refine ⟨hL,?_⟩
  refine (show lpNorm J 2 volume ≤ spatialSobolevTraceSize U m t from ?_).trans
    ((Real.le_norm_self _).trans ((spatialSobolevTraceSize U m).norm_coe_le_norm t))
  change lpNorm J 2 volume ≤ Real.sqrt (∑ k ∈ range (m+1), (m.choose k:ℝ)*
    ∑ w : Fin k → Fin 3, ‖U ((List.ofFn w).map axis) t‖^2)
  apply (Real.le_sqrt lpNorm_nonneg (sum_nonneg fun _ _ => by positivity)).mpr
  rw [hEnergy]
  have hMain := single_le_sum (s := range (m+1))
    (f := fun k => (m.choose k:ℝ)*∑ w : Fin k → Fin 3, ‖U ((List.ofFn w).map axis) t‖^2)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self m))
  simpa only [Nat.choose_self,Nat.cast_one,one_mul] using hMain

end ChaplyginBlowup.Acoustic
