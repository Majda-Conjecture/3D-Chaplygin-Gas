import ChaplyginBlowup.SpatialMultiplierTraceProduct
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Strong time differentiation of the actual spatial Leibniz terms retains
both coefficient and solution derivatives. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

set_option maxHeartbeats 6500000 in
/-- Time differentiation of each ordered spatial product on the closed slab. -/
theorem spatialMultiplierTraceProduct_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    (M M₁ : List Space → Trace T (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K))
    (U U₁ : List Space → Trace T (HilbertSpatialL2 K))
    (w : List Space) (t : Icc (0:ℝ) T)
    (hM : ∀ j, j.length ≤ w.length →
      HasDerivWithinAt (traceExtension hT (M j)) (M₁ j t) (Icc 0 T) t)
    (hU : ∀ j, j.length ≤ w.length →
      HasDerivWithinAt (traceExtension hT (U j)) (U₁ j t) (Icc 0 T) t) :
    HasDerivWithinAt (traceExtension hT (spatialMultiplierTraceProduct M U w))
      (spatialMultiplierTraceProduct M U₁ w t+spatialMultiplierTraceProduct M₁ U w t) (Icc 0 T) t := by
  let f (p : List Space × List Space) (s : ℝ) :=
    (traceExtension (E := HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K) hT (M p.1) s)
      (traceExtension hT (U p.2) s)
  let a (p : List Space × List Space) := M p.1 t (U₁ p.2 t)
  let b (p : List Space × List Space) := M₁ p.1 t (U p.2 t)
  have hTerm (p : List Space × List Space) (hp : p ∈ derivativePartitions w) :
      HasDerivWithinAt (f p) (a p+b p) (Icc 0 T) t := by
    have hLen := derivativePartitions_length hp
    have he : projIcc 0 T hT (t:ℝ) = t := by
      rw [projIcc_of_mem hT t.property]
    simpa only [f,a,b,traceExtension,he,add_comm] using
      (hM p.1 (by omega)).clm_apply (hU p.2 (by omega))
  have hList (l : List (List Space × List Space)) (hl : ∀ p ∈ l, p ∈ derivativePartitions w) :
      HasDerivWithinAt (fun s => (l.map fun p => f p s).sum)
        ((l.map a).sum+(l.map b).sum) (Icc 0 T) t := by
    induction l with
    | nil => simpa using (hasDerivWithinAt_const (t:ℝ) (Icc 0 T) (0 : HilbertSpatialL2 K))
    | cons p l ih =>
      have h := (hTerm p (hl p (List.mem_cons_self ..))).add
        (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
      simpa only [List.map_cons,List.sum_cons,add_add_add_comm,Pi.add_def] using h
  exact hList (derivativePartitions w) (fun _ hp => hp)

end ChaplyginBlowup.Acoustic
