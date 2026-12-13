import ChaplyginBlowup.FiniteSpatialSobolevContinuousTrace
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! A low finite-order correction has a bounded continuous spatial
representative. The representative is a continuous linear readout of
the same Sobolev word. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 6000000 in
theorem exists_boundedSobolevWordTraceCLM
    {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (w : List Space) (hw : w.length+2 ≤ m)
    (R : List Space → X →L[ℝ] Trace T (HilbertSpatialL2 E))
    (hWeak : ∀ U t, HasSpatialWeakDerivativesTo m (fun l => R l U t)) :
    ∃ B : X →L[ℝ] Trace T (Space →ᵇ E),
      ∀ U t, (R w U t : Space → E) =ᵐ[volume] (B U t : Space → E) := by
  have hExists (U : X) : ∃ b : Trace T (Space →ᵇ E),
      ∀ t, (R w U t : Space → E) =ᵐ[volume] (b t : Space → E) := by
    obtain ⟨A,hA⟩ := exists_finiteSobolev_boundedSpatialTrace m (fun l => R l U) (hWeak U)
    exact ⟨A w,hA w hw⟩
  choose B hB using hExists
  let P : X →ₗ[ℝ] Trace T (Space →ᵇ E) :=
    { toFun := B
      map_add' := by
        intro U V
        apply ContinuousMap.ext
        intro t
        apply BoundedContinuousFunction.ext
        intro x
        have hAe : (B (U+V) t : Space → E) =ᵐ[(volume : Measure Space)] fun y => B U t y+B V t y := by
          have hR : R w (U+V) t = R w U t+R w V t := by simp only [map_add,ContinuousMap.add_apply]
          filter_upwards [hB (U+V) t,hB U t,hB V t,
            Lp.coeFn_add (R w U t) (R w V t)] with y hUV hU hV hAdd
          change (R w (U+V) t) y = B (U+V) t y at hUV
          rw [hR,hAdd] at hUV
          change (R w U t) y+(R w V t) y = _ at hUV
          rw [hU,hV] at hUV
          exact hUV.symm
        exact congrFun (Measure.eq_of_ae_eq hAe (B (U+V) t).continuous
          ((B U t).continuous.add (B V t).continuous)) x
      map_smul' := by
        intro c U
        apply ContinuousMap.ext
        intro t
        apply BoundedContinuousFunction.ext
        intro x
        have hAe : (B (c • U) t : Space → E) =ᵐ[(volume : Measure Space)] fun y => c • B U t y := by
          have hR : R w (c • U) t = c • R w U t := by simp only [map_smul,ContinuousMap.smul_apply]
          filter_upwards [hB (c • U) t,hB U t,Lp.coeFn_smul c (R w U t)] with y hCU hU hSmul
          change (R w (c • U) t) y = B (c • U) t y at hCU
          rw [hR,hSmul] at hCU
          change c • (R w U t) y = _ at hCU
          rw [hU] at hCU
          exact hCU.symm
        exact congrFun (Measure.eq_of_ae_eq hAe (B (c • U) t).continuous
          ((B U t).continuous.const_smul c)) x }
  obtain ⟨C,hC,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  choose K hK hBound using fun l : List Space => (R l).bound
  let M := C*∑ j : Fin 3,
    (K w+2*K (axis j::w)+K (axis j::axis j::w))
  have hM : 0 ≤ M := mul_nonneg hC.le (Finset.sum_nonneg fun j _ =>
    add_nonneg (add_nonneg (hK w).le (mul_nonneg zero_le_two (hK (axis j::w)).le)) (hK (axis j::axis j::w)).le)
  refine ⟨P.mkContinuous M ?_,fun U => hB U⟩
  intro U
  apply (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg U))).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hM (norm_nonneg U))).mpr
  have hA := (hSup (fun l => R l U t) m
    (fun l hl e => hWeak U t l e hl) w hw).1
  have hNorm (l : List Space) : ‖R l U t‖ ≤ K l*‖U‖ :=
    ((R l U).norm_coe_le_norm t).trans (hBound l U)
  have hAE : ∀ᵐ x : Space ∂volume, ‖B U t x‖ ≤ M*‖U‖ := by
    filter_upwards [hA,hB U t] with x hx he
    rw [← he]
    refine hx.trans ?_
    dsimp only [M]
    rw [mul_assoc,Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Finset.sum_le_sum
    intro j _
    rw [add_mul,add_mul,mul_assoc]
    exact add_le_add
      (add_le_add (hNorm w) (mul_le_mul_of_nonneg_left (hNorm (axis j::w)) zero_le_two))
      (hNorm (axis j::axis j::w))
  let S := {x : Space | ‖B U t x‖ ≤ M*‖U‖}
  have hClosed : IsClosed S := isClosed_le (B U t).continuous.norm continuous_const
  have hDense : Dense S := Measure.dense_of_ae hAE
  have hAll : S = univ := hClosed.closure_eq.symm.trans hDense.closure_eq
  intro x
  change x ∈ S
  rw [hAll]
  exact mem_univ x

end ChaplyginBlowup.Acoustic
