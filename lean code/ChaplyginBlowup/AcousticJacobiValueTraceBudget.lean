import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.AcousticJacobiPhysicalSourceRegularity
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.SpatialGradientAssembly

/-! Coordinate estimates for the Bessel terms bound the real Jacobi
source trace itself. Uniqueness of the weak derivatives identifies the
estimates with any construction of that same source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 8500000 in
theorem norm_jacobiPhysicalValue_traceJet_le {T : ℝ} (hT : 0 < T) {n : ℕ}
    (U : Fin 3 → List Space → Trace T ScalarL2) (V : List Space → Trace T SpatialL2)
    (hU : ∀ i t, HasSpatialWeakDerivativesTo n (fun l => U i l t))
    (hV : ∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t))
    (hRep : ∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (U i []) t x = traceExtension hT.le (V []) t x i) :
    ∀ l : List Space, l.length ≤ n → ∀ t : Icc (0:ℝ) T,
      ‖V l t‖ ≤ ∑ i : Fin 3, ‖spatialAxisInsert i‖*‖U i l t‖ := by
  let B (i : Fin 3) (l : List Space) : Trace T ScalarL2 :=
    (spatialComponent i).compLeftContinuous ℝ (Icc (0:ℝ) T) (V l)
  have hB (i : Fin 3) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo n (fun l => B i l t) :=
    fun l e hl => (hV t l e hl).compLpL (EuclideanSpace.proj i)
  have hB₀ (i : Fin 3) : B i [] = U i [] := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le (B i []),traceToLp_ae hT.le (U i []),hRep i]
      with t h₁ h₂ h₃
    rw [h₁,h₂]
    let s := projIcc 0 T hT.le t
    change spatialComponent i (V [] s) = U i [] s
    apply Lp.ext
    filter_upwards [spatialComponent_ae i (V [] s),h₃] with x hx hux
    exact hx.trans hux.symm
  intro l hl t
  have hEq (i : Fin 3) : spatialComponent i (V l t) = U i l t :=
    (hB i t).eq_of_base (hU i t)
      (congrArg (fun F : Trace T ScalarL2 => F t) (hB₀ i)) l hl hl
  let W (i : Fin 3) := spatialAxisInsert i (U i l t)
  have hW (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), W i x = (V l t x i) • axis i := by
    have hWi : W i = spatialAxisInsert i (spatialComponent i (V l t)) :=
      congrArg (spatialAxisInsert i) (hEq i).symm
    rw [hWi]
    filter_upwards [spatialAxisInsert_ae i (spatialComponent i (V l t)),
      spatialComponent_ae i (V l t)] with x hx h'
    rw [hx,h']
  have hSum : (∑ i : Fin 3, W i) = V l t := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ W,ae_all_iff.mpr hW] with x hx hi
    rw [show (∑ i : Fin 3, W i) x = ∑ i : Fin 3, W i x from hx]
    simp only [hi]
    simpa only [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (V l t x)
  rw [← hSum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (spatialAxisInsert i).le_opNorm _)

set_option maxHeartbeats 8300000 in
/-- A bound for the actual real value source, using coordinate estimates
for the same continuous representative. The norm is the physical
Fourier Sobolev norm with Euclidean summation over the three components. -/
theorem exists_jacobiPhysicalValue_sobolevTraceBound {T : ℝ} (hT : 0 < T)
    {ρ : SpaceTime → ℝ} (n : ℕ) (G : MassSlabL2 T ρ)
    (U : Fin 3 → List Space → Trace T ScalarL2)
    (hU : ∀ i t, HasSpatialWeakDerivativesTo n (fun l => U i l t))
    (h₀ : ∀ i, U i [] (leftEndpoint hT.le) = 0)
    (hRep : ∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (U i []) t x = G (t,x) i)
    {B : Fin 3 → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hWord : ∀ i (l : List (Fin 3)), l.length ≤ n → ‖U i (l.map axis)‖ ≤ B i) :
    ∃ V : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      V [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le (V []) t x = G (t,x)) ∧
      ‖spatialSobolevTraceSize V n‖ ≤ (2:ℝ)^n*(∑ i, ‖spatialAxisInsert i‖*B i) := by
  obtain ⟨V,hV,hZ,hR⟩ := exists_jacobiPhysicalValue_traceJets hT n G U hU h₀ hRep
  have hSame (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (U i []) t x = traceExtension hT.le (V []) t x i := by
    filter_upwards [hRep i,hR] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx hy
    exact hx.trans (congrArg (fun a : Space => a i) hy).symm
  have hN := norm_jacobiPhysicalValue_traceJet_le hT U V hU hV hSame
  refine ⟨V,hV,hZ,hR,spatialSobolevTraceSize_le_of_wordBounds n V
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hB i)) ?_⟩
  intro k hk I
  let l := List.ofFn I
  have hlen : l.length ≤ n := by simpa only [l,List.length_ofFn] using hk
  apply (ContinuousMap.norm_le _ (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hB i))).mpr
  intro t
  exact (hN (l.map axis) (by simpa only [List.length_map] using hlen) t).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (((U i (l.map axis)).norm_coe_le_norm t).trans (hWord i l hlen)) (norm_nonneg _))

end ChaplyginBlowup.Acoustic
