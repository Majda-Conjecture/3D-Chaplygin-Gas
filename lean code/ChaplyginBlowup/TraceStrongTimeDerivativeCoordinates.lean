import ChaplyginBlowup.TraceStrongTimeDerivativeAllWords
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Recover a strong time derivative of a physical fibre from the strong
derivatives of its finitely many physical components. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {ι : Type*} [Fintype ι]

private theorem sum_compLpL_coordinate_reconstruction
    (P : ι → K →L[ℝ] ℝ) (J : ι → ℝ →L[ℝ] K) (hR : ∀ u, ∑ i, J i (P i u) = u)
    (u : HilbertSpatialL2 K) :
    (∑ i, (J i).compLpL 2 (volume : Measure Space) ((P i).compLpL 2 volume u)) = u := by
  let p (i : ι) := (P i).compLpL 2 (volume : Measure Space) u
  let f (i : ι) := (J i).compLpL 2 (volume : Measure Space) (p i)
  have hP (i : ι) := (P i).coeFn_compLpL u
  have hJ (i : ι) := (J i).coeFn_compLpL (p i)
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ f,ae_all_iff.mpr hJ,ae_all_iff.mpr hP]
    with x hx hj hp
  change (∑ i, f i) x = u x
  rw [hx]
  simpa only [f,p,hj,hp] using hR (u x)

set_option maxHeartbeats 6500000 in
/-- Each coordinate projection is applied to the same physical trace.
The strong derivative holds in the full Hilbert norm. -/
theorem trace_hasDerivWithinAt_of_fibreCoordinates {T : ℝ} (hT : 0 ≤ T)
    (P : ι → K →L[ℝ] ℝ) (J : ι → ℝ →L[ℝ] K) (hR : ∀ u, ∑ i, J i (P i u) = u)
    (U V : Trace T (HilbertSpatialL2 K)) (t : Icc (0:ℝ) T)
    (h : ∀ i, HasDerivWithinAt
      (fun s => (P i).compLpL 2 (volume : Measure Space) (traceExtension hT U s))
      ((P i).compLpL 2 (volume : Measure Space) (V t)) (Icc 0 T) t) :
    HasDerivWithinAt (traceExtension hT U) (V t) (Icc 0 T) t := by
  let L (i : ι) := (J i).compLpL 2 (volume : Measure Space)
  have hs : HasDerivWithinAt (fun s => ∑ i, L i ((P i).compLpL 2
      (volume : Measure Space) (traceExtension hT U s)))
      (∑ i, L i ((P i).compLpL 2 (volume : Measure Space) (V t))) (Icc 0 T) t := by
    apply HasDerivWithinAt.fun_sum
    intro i _
    have hL : HasFDerivAt (⇑(L i)) (L i)
        ((P i).compLpL 2 (volume : Measure Space) (traceExtension hT U t)) :=
      (L i).hasFDerivAt
    exact hL.comp_hasDerivWithinAt (t:ℝ) (h i)
  simpa only [L,sum_compLpL_coordinate_reconstruction P J hR] using hs

end ChaplyginBlowup.Acoustic
