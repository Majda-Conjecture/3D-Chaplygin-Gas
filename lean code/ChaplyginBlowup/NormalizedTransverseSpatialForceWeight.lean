import ChaplyginBlowup.ProfileClosedSlabTimeSlices
import ChaplyginBlowup.TransverseLabelTimeStepWeight
import ChaplyginBlowup.TransversePhysicalForcingMemLp
import ChaplyginBlowup.TransverseTimeLeibniz
import ChaplyginBlowup.GramInverseFrameBound
import ChaplyginBlowup.ClosedSlabTraceCurrying

/-! The actual Gram projection of the spatial force, with the same
mixed time and label-angle norms as in the transverse recurrence. -/

noncomputable section

open Set ContinuousLinearMap MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Ray

open TimeSobolev Variational DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem contDiffOn_transverseTimeSlice {T : ℝ} (hT : 0 < T)
    {L : Set (Space × ℝ)} (hL : IsOpen L) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u : ℝ × (Space × ℝ) → B} (hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ L))
    (t : Icc (0:ℝ) T) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun x => iteratedDerivWithin j (fun s => u (s,x)) (Icc 0 T) t) L :=
  (profile_timeJet_contDiffOn_closedSlab hT hL hu j).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => ⟨t.property,hx⟩)

set_option maxHeartbeats 12500000 in
/-- Apply the real frame projection to the spatial form of the force. If
the exact source has been read from the remainder, the projected trace
uses the same time order, including at the two closed endpoints. -/
theorem normalizedTransverse_force_mixedWeight_le_of_spatialSource
    {T ℓ w R a r : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hr : 0 ≤ r)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {O : Set Space} (hO : IsOpen O)
    (hRegion : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
    (Q : Space → Trace T (E →L[ℝ] Space)) (f : Space × ℝ → Trace T E)
    (F : ℝ × (Space × ℝ) → Space) (t : Icc (0:ℝ) T) (k : ℕ) (q : ℝ) (C H : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let L := O ×ˢ (univ : Set ℝ)
    let S := I ×ˢ L
    let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
    let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
    let Hf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (f z.2) z.1
    let Pj (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun s => P (s,x)) I t
    let Fj (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun s => F (s,x)) I t
    let fj (x : Space × ℝ) := iteratedDerivWithin k (fun s => Hf (s,x)) I t
    let ν := transverseWeightedLabelAngleMeasure ℓ w R
    ContDiffOn ℝ ∞ P S → ContDiffOn ℝ ∞ F S →
    (∀ x ∈ L, ∀ s : I, f x s = P (s,x) (F (s,x))) →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ m (x : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet transverseLabelAngleAxis (Pj j) x.val m‖ ≤ C j * weight m a r) →
    (∀ j ≤ k, ∀ m,
      let jet (x : transverseLabelAngleRegion ℓ) := q • orderedWordJet transverseLabelAngleAxis (Fj j) x.val m
      MemLp jet p ν ∧ lpNorm jet p ν ≤ H j * weight m a r) →
    ∀ m, let jet (x : transverseLabelAngleRegion ℓ) := q • orderedWordJet transverseLabelAngleAxis fj x.val m
      MemLp jet p ν ∧ lpNorm jet p ν ≤
        (∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) * (3 * C j * H (k-j))) * weight m a r := by
  intro I L S Qf P Hf Pj Fj fj ν hP hF hRead hC hH hCoeff hBudget
  have hL : IsOpen L := hO.prod isOpen_univ
  have hEq : EqOn fj (fun x => (0 : E) +
      ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) • Pj j x (Fj (k-j) x)) L := by
    intro x hx
    have hPath : ContDiff ℝ ∞ (fun s : ℝ => (s,x)) := contDiff_id.prodMk contDiff_const
    have hMap : MapsTo (fun s : ℝ => (s,x)) I S := fun _ hs => ⟨hs,hx⟩
    have hSame : EqOn (fun s => Hf (s,x)) (fun s => P (s,x) (F (s,x))) I := by
      intro s hs
      simpa only [Hf,traceExtension,projIcc_of_mem hT.le hs] using hRead x hx ⟨s,hs⟩
    have h := iteratedDerivWithin_clm_apply_eq_sum (uniqueDiffOn_Icc hT)
      (B := fun s => P (s,x)) (w := fun s => F (s,x))
      (hP.comp hPath.contDiffOn hMap) (hF.comp hPath.contDiffOn hMap) k t.property
    rw [show fj x = iteratedDerivWithin k (fun s => Hf (s,x)) I t from rfl,
      iteratedDerivWithin_congr hSame t.property]
    simpa only [zero_add,Nat.cast_smul_eq_nsmul,I,Pj,Fj,Function.comp_apply] using h
  have hZero (m : ℕ) : (fun x : transverseLabelAngleRegion ℓ =>
      q • orderedWordJet transverseLabelAngleAxis (fun _ => (0 : E)) x.val m) = 0 := by
    funext x
    have he : orderedWordJet transverseLabelAngleAxis (fun _ => (0 : E)) x.val m = 0 := by
      apply PiLp.ext
      intro v
      exact congrFun (orderedDerivative_zero (List.ofFn (transverseLabelAngleAxis ∘ v))) x.val
    simp [he]
  have h := memLp_and_lpNorm_transverseTimeStep_le_weight hp hL
    (fun x : transverseLabelAngleRegion ℓ => x.val) continuous_subtype_val (fun x => hRegion x.property)
    transverseLabelAngleAxis k q Pj Fj (fun _ => (0 : E)) fj
    (fun j _ => contDiffOn_transverseTimeSlice hT hL hP t j)
    (fun j _ => contDiffOn_transverseTimeSlice hT hL hF t j) contDiffOn_const hEq
    (F := 0) C H ha hr hC hH hCoeff hBudget
    (fun m => by
      let u (x : transverseLabelAngleRegion ℓ) :=
        q • orderedWordJet transverseLabelAngleAxis (fun _ => (0 : E)) x.val m
      change MemLp u p ν ∧ lpNorm u p ν ≤ 0 * weight m a r
      rw [show u = 0 from hZero m]
      simp)
  simpa only [zero_add] using h

end ChaplyginBlowup.Ray
