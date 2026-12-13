import ChaplyginBlowup.TraceStrongTimeDerivativeFromFlux
import ChaplyginBlowup.AcousticWeakSpatialBalance
import ChaplyginBlowup.AcousticWeakBalanceC1Test
import ChaplyginBlowup.ProductL2Slices

/-! The true time derivative of every spatial word is obtained by
differentiating the same weak flux equation in space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- Joint L² representative of any closed physical trace. -/
def jointTraceL2 {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    {T : ℝ} (hT : 0 ≤ T) (U : Trace T (HilbertSpatialL2 K)) :
    JointL2 K (timeMeasure T) (volume : Measure Space) :=
  productL2Slices.symm (traceToLp hT U)

theorem jointTraceL2_slice_ae {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] {T : ℝ} (hT : 0 ≤ T) (U : Trace T (HilbertSpatialL2 K)) :
    ∀ᵐ t ∂timeMeasure T, (fun x => jointTraceL2 hT U (t,x)) =ᵐ[volume] traceToLp hT U t := by
  have h := productL2Slices_ae (jointTraceL2 hT U)
  rw [show productL2Slices (jointTraceL2 hT U) = traceToLp hT U from
    productL2Slices.apply_symm_apply _] at h
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx
  exact hx.symm

private theorem slabWeakSpatialDerivative_of_trace {T : ℝ} (hT : 0 ≤ T) {e : Space}
    {u du : SpaceTime → ℝ} (U D : Trace T ScalarL2)
    (hu : MemLp u 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hdu : MemLp du 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT U t)
    (hD : ∀ᵐ t ∂timeMeasure T, (fun x => du (t,x)) =ᵐ[volume] traceToLp hT D t)
    (h : ∀ t : Icc (0:ℝ) T, IsSpatialWeakDerivative e (U t) (D t)) :
    IsSlabWeakSpatialDerivative (Ioo 0 T) e u du := by
  apply IsSlabWeakSpatialDerivative.of_slice measurableSet_Ioo
    (locallyIntegrableOn_openSlab_of_memLp hu) (locallyIntegrableOn_openSlab_of_memLp hdu)
  rw [restrict_Ioo_eq_restrict_Ioc]
  change ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (traceToLp hT U t) (traceToLp hT D t) ∧ _
  filter_upwards [traceToLp_ae hT U,traceToLp_ae hT D,hU,hD] with t ht hdt hu' hdu'
  exact ⟨ht.symm ▸ hdt.symm ▸ h (projIcc 0 T hT t),hu'.symm,hdu'.symm⟩

set_option maxHeartbeats 15000000 in
/-- All spatial words of the same solution have the actual strong time
rates in the corresponding Sobolev traces, up to both closed endpoints. -/
theorem WeakBalanceOn.trace_allSpatialWords_hasDerivWithinAt {T : ℝ} (hT : 0 < T)
    (U B : List Space → Trace T ScalarL2) (A : List Space → Trace T (HilbertSpatialL2 Space))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hB : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => B w t))
    (hA : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => A w t))
    (h : WeakBalanceOn (Ioo 0 T) (jointTraceL2 hT.le (U [])) (jointTraceL2 hT.le (A []))
      (jointTraceL2 hT.le (B []))) :
    ∀ (w : List Space) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w))
      (B w t+∑ i : Fin 3, spatialComponent i (A (axis i::w) t)) (Icc 0 T) t := by
  let f (w : List Space) := jointTraceL2 hT.le (U w)
  let g (w : List Space) := jointTraceL2 hT.le (B w)
  let v (w : List Space) := jointTraceL2 hT.le (A w)
  let coord (i : Fin 3) (w : List Space) : Trace T ScalarL2 :=
    (spatialComponent i).compLeftContinuous ℝ (Icc (0:ℝ) T) (A w)
  have hv (i : Fin 3) (w : List Space) :
      ∀ᵐ t ∂timeMeasure T, (fun x => v w (t,x) i) =ᵐ[volume] traceToLp hT.le (coord i w) t := by
    filter_upwards [jointTraceL2_slice_ae hT.le (A w),traceToLp_ae hT.le (A w),
      traceToLp_ae hT.le (coord i w)] with t hs hu' hc
    let r := projIcc 0 T hT.le t
    rw [show traceToLp hT.le (coord i w) t = coord i w r from hc]
    change (fun x => v w (t,x) i) =ᵐ[volume] spatialComponent i (A w r)
    filter_upwards [hs,spatialComponent_ae i (A w r)] with x hx hC
    rw [hC,hx,show traceToLp hT.le (A w) t = A w r from hu']
  have hBal (w : List Space) : WeakBalanceOn (Ioo 0 T) (f w) (v w) (g w) := by
    induction w with
    | nil => exact h
    | cons e w ih =>
      have hDif {X : List Space → Trace T ScalarL2}
          (hX : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => X l t)) :
          IsSlabWeakSpatialDerivative (Ioo 0 T) e
            (jointTraceL2 hT.le (X w)) (jointTraceL2 hT.le (X (e::w))) :=
        slabWeakSpatialDerivative_of_trace hT.le (X w) (X (e::w)) (Lp.memLp _) (Lp.memLp _)
          (jointTraceL2_slice_ae hT.le _) (jointTraceL2_slice_ae hT.le _)
          (fun t => hX (w.length+1) t w e (Nat.lt_succ_self _))
      refine ih.spatialDerivative (hDif hU) ?_ (hDif hB)
      intro i
      let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      have hL (l : List Space) : MemLp (fun z => v l z i) 2 ((timeMeasure T).prod volume) :=
        P.comp_memLp' (Lp.memLp (v l))
      exact slabWeakSpatialDerivative_of_trace hT.le (coord i w) (coord i (e::w))
        (hL w) (hL (e::w)) (hv i w) (hv i (e::w))
        (fun t => (hA (w.length+1) t w e (Nat.lt_succ_self _)).compLpL P)
  intro w t
  have hA₁ (s : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo 1 (fun l => A (l++w) s) := by
    intro l e hl
    have hw : (l++w).length < w.length+1 := by rw [List.length_append]; omega
    exact hA (w.length+1) s (l++w) e hw
  exact (hBal w).trace_hasDerivWithinAt_of_spatialFluxTraces hT (U w) (B w)
    (fun l => A (l++w)) (jointTraceL2_slice_ae hT.le _) (jointTraceL2_slice_ae hT.le _)
    (jointTraceL2_slice_ae hT.le _) hA₁ t

end ChaplyginBlowup.Acoustic
