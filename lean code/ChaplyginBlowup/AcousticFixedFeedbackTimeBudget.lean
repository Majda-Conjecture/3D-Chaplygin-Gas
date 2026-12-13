import ChaplyginBlowup.AcousticFeedbackCommutatorTime
import ChaplyginBlowup.AcousticFiniteMultiplierTrace
import ChaplyginBlowup.FixedContinuousSobolevMultiplier

/-! The original fixed-order feedback commutator in the weak acoustic
energy estimate uses only preceding derivatives of the same trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 15000000 in
/-- Estimate the actual finite commutator before any scalar or vector
projection. The time norm of the field stops at order `n`, while the
coefficient words run through the full word of length `n+1`. -/
theorem exists_acousticFeedbackCommutator_fixed_timeControl
    {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (w : List (Fin 3)) (hw : w.length ≤ n+1)
    (Q : Icc (0:ℝ) T → Space → AcousticFibre →L[ℝ] AcousticFibre)
    (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (hQj : HasContinuousBoundedSpatialDerivativesTo (n+1) Q)
    {D : ℝ} (hD : 0 ≤ D)
    (hCap : ∀ t (l : List (Fin 3)), l ≠ [] → l.length ≤ n+1 → ∀ x,
      ‖orderedDerivative (l.map axis) (Q t) x‖ ≤ D)
    (U : List Space → Trace T EnergySpace) :
    let V (l : List Space) := traceToLp hT (U l)
    (∀ s : Icc (0:ℝ) T, MemLp (acousticFeedbackCommutatorWord (Q s) (fun l => U l s) w) 2
      (volume : Measure Space)) ∧
    ∃ g : TimeL2 T ℝ,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        lpNorm (acousticFeedbackCommutatorWord (Q s) (fun l => U l s) w) 2 volume ≤ ‖g t‖) ∧
      ‖g‖ = (2:ℝ)^w.length*D*‖timeSpatialWordControl V n‖ := by
  intro V
  obtain ⟨B,hB,_⟩ := exists_finite_spatialMultiplierTrace Q hQ hQj
  let S (t : Icc (0:ℝ) T) (l : List Space) := U l t
  let C (t : Icc (0:ℝ) T) := spatialWeakCommutator (fun l => B l t) (S t) (w.map axis)
  have hRep (t : Icc (0:ℝ) T) :
      (C t : Space → AcousticFibre) =ᵐ[volume] acousticFeedbackCommutatorWord (Q t) (S t) w :=
    acousticFeedbackCommutatorWord_ae_of_multiplier (Q t) (fun l => B l t) (S t) w
      (fun l hl => hB l (hl.trans hw) t)
  have hMem (t : Icc (0:ℝ) T) :
      MemLp (acousticFeedbackCommutatorWord (Q t) (S t) w) 2 (volume : Measure Space) :=
    (Lp.memLp (C t)).ae_eq (hRep t)
  have hOp (t : Icc (0:ℝ) T) (l : List (Fin 3)) (hne : l ≠ []) (hlen : l.length ≤ w.length) :
      ‖B (l.map axis) t‖ ≤ D := by
    have hlen' : (l.map axis).length ≤ n+1 := by simpa only [List.length_map] using hlen.trans hw
    have hSmooth := orderedDerivative_contDiffOn isOpen_univ (l.map axis) (hQ t).contDiffOn
    have hPt : ∀ᵐ x ∂(volume : Measure Space), ‖orderedDerivative (l.map axis) (Q t) x‖ ≤ D :=
      Eventually.of_forall (hCap t l hne (hlen.trans hw))
    have hL := memLp_top_of_bound (contDiffOn_univ.mp hSmooth).continuous.aestronglyMeasurable D hPt
    exact spatialMultiplier_norm_le_of_ae_action hL (B (l.map axis) t) (hB _ hlen' t) hD hPt
  let K := (2:ℝ)^w.length*D
  let x := timeSpatialWordControl V n
  have hK : 0 ≤ K := mul_nonneg (by positivity) hD
  let g : TimeL2 T ℝ := K • x
  have hCtl : ∀ᵐ t ∂timeMeasure T, ∀ j : ℕ, ∀ i : Fin j → Fin 3,
      V ((List.ofFn i).map axis) t = U ((List.ofFn i).map axis) (projIcc 0 T hT t) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => traceToLp_ae hT (U ((List.ofFn i).map axis))
  refine ⟨hMem,g,?_,by simp only [g,K,x,norm_smul,Real.norm_of_nonneg hK]⟩
  filter_upwards [hCtl,timeSpatialWordControl_dominates V n,Lp.coeFn_smul K x] with t hTrep hTx hG
  let s := projIcc 0 T hT t
  have hWord (j : ℕ) (hj : j < w.length) : spatialWordMaximum (S s) j ≤ x t := by
    have he : spatialWordMaximum (S s) j = spatialWordMaximum (fun l => V l t) j := by
      simp only [spatialWordMaximum,S,s,← hTrep j]
    rw [he]
    exact hTx.2 j (by omega)
  have hNorm : lpNorm (acousticFeedbackCommutatorWord (Q s) (S s) w) 2 volume = ‖C s‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hRep s),toReal_eLpNorm (hMem s).1]
  change lpNorm (acousticFeedbackCommutatorWord (Q s) (S s) w) 2 volume ≤ ‖g t‖
  rw [hNorm,show g t = K*x t from hG,Real.norm_of_nonneg (mul_nonneg hK hTx.1)]
  exact norm_spatialWeakCommutator_le_of_operatorBound (fun l => B l s) (S s) w hD hTx.1 (hOp s) hWord

end ChaplyginBlowup.Acoustic
