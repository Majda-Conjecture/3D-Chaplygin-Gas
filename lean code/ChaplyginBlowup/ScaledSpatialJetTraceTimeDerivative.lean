import ChaplyginBlowup.ScaledSpatialJetTrace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Strong time derivatives of the actual coordinate traces give the strong
time derivative in the normalized Sobolev space. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Topology
namespace ChaplyginBlowup.Sobolev

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Restrict the spatial order of a continuous trace without modifying any of
the retained weak derivatives. -/
theorem lowerScaledSpatialJetGraph_traceOfWeakWords {T freq : ℝ} (hf : 0 < freq) {n m : ℕ}
    (hnm : n ≤ m) (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hV : ∀ t, HasSpatialWeakDerivativesTo n (fun w => U w t)) (t : Icc (0:ℝ) T) :
    lowerScaledSpatialJetGraph hf hnm (scaledSpatialJetTraceOfWeakWords hf U hU t) =
      scaledSpatialJetTraceOfWeakWords hf U hV t := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext w
  let A := (lowerScaledSpatialJetGraph hf hnm (scaledSpatialJetTraceOfWeakWords hf U hU t)).1
  let B := (scaledSpatialJetTraceOfWeakWords hf U hV t).1
  have he : spatialJetRead freq n w A = spatialJetRead freq n w B := by
    simp only [A,B,lowerScaledSpatialJetGraph_read hf,spatialJetRead_scaledSpatialJetTraceOfWeakWords]
    rfl
  change A w = B w
  have hmul := congrArg (spatialJetNormFactor freq n w • ·) he
  change (spatialJetNormFactor freq n w) • ((spatialJetNormFactor freq n w)⁻¹ • A w) =
    (spatialJetNormFactor freq n w) • ((spatialJetNormFactor freq n w)⁻¹ • B w) at hmul
  simpa only [smul_smul,mul_inv_cancel₀ (spatialJetNormFactor_pos hf n w).ne',one_smul] using hmul

set_option maxHeartbeats 6500000 in
/-- Package actual strong time derivatives in the same spatial Sobolev graph.
The derivative is in the graph norm and holds at both ends of the slab. -/
theorem scaledSpatialJetTraceOfWeakWords_hasDerivWithinAt {T freq : ℝ} (hT : 0 ≤ T)
    (hf : 0 < freq) {m : ℕ} (U V : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hV : ∀ t, HasSpatialWeakDerivativesTo m (fun w => V w t)) (t : Icc (0:ℝ) T)
    (hD : ∀ w, w.length ≤ m →
      HasDerivWithinAt (traceExtension hT (U w)) (V w t) (Icc 0 T) t) :
    HasDerivWithinAt (traceExtension hT (scaledSpatialJetTraceOfWeakWords hf U hU))
      (scaledSpatialJetTraceOfWeakWords hf V hV t) (Icc 0 T) t := by
  let X := scaledSpatialJetTraceOfWeakWords hf U hU
  let Y := scaledSpatialJetTraceOfWeakWords hf V hV
  let wDir (w : SpatialJetIndex m) := (List.ofFn w.2).map axis
  let F (s : ℝ) (w : SpatialJetIndex m) := spatialJetNormFactor freq m w •
    traceExtension hT (U (wDir w)) s
  let G (w : SpatialJetIndex m) := spatialJetNormFactor freq m w • V (wDir w) t
  have hF : HasDerivWithinAt F G (Icc 0 T) t := by
    apply hasDerivWithinAt_pi.mpr
    intro w
    have hw : (wDir w).length ≤ m := by
      simpa only [wDir,List.length_map,List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt
    exact (hD (wDir w) hw).const_smul (spatialJetNormFactor freq m w)
  let M := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialJetIndex m => HilbertSpatialL2 K)).symm.toContinuousLinearMap
  have hM : HasDerivWithinAt (fun s => (traceExtension hT X s).1) (Y t).1 (Icc 0 T) t :=
    (M.hasFDerivAt (x := F t)).comp_hasDerivWithinAt (t:ℝ) hF
  rw [hasDerivWithinAt_iff_tendsto_slope] at hM ⊢
  change Filter.Tendsto (slope (traceExtension hT X) t) _ (𝓝 (Y t))
  apply tendsto_subtype_rng.mpr
  change Filter.Tendsto (slope (fun s => (traceExtension hT X s).1) t) _ (𝓝 (Y t).1)
  exact hM

end ChaplyginBlowup.Sobolev
