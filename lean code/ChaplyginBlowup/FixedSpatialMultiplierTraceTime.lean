import ChaplyginBlowup.ContinuousSobolevBilinearProductTime

/-! A fixed spatial multiplier commutes with the strong time derivative
on each ordered Sobolev trace, including at the closed endpoints. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 20000000 in
theorem fixedSpatialMultiplierTrace_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    (C : Space → K →L[ℝ] K) (hC : ContDiff ℝ ∞ C)
    (hCB : ∀ w : List Space, ∃ B : ℝ, ∀ x, ‖orderedDerivative w C x‖ ≤ B)
    (U U₁ V V₁ : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hU₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U₁ w t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (hV₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V₁ w t))
    (hV₀ : ∀ t, (V [] t : Space → K) =ᵐ[volume] fun x => C x (U [] t x))
    (hV₁₀ : ∀ t, (V₁ [] t : Space → K) =ᵐ[volume] fun x => C x (U₁ [] t x))
    (hUt : ∀ w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT (U w)) (U₁ w t) (Icc 0 T) t) :
    ∀ w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT (V w)) (V₁ w t) (Icc 0 T) t := by
  let I := Icc (0:ℝ) T
  let L := HilbertSpatialL2 K
  choose b hb using hCB
  let M (w : List Space) : Trace T (L →L[ℝ] L) :=
    ContinuousMap.const I (spatialOrderedMultiplier hC b hb w)
  have hM₀ (t : I) (y : L) : (M [] t y : Space → K) =ᵐ[volume] fun x => C x (y x) := by
    change (spatialOrderedMultiplier hC b hb [] y : Space → K) =ᵐ[volume] _
    unfold spatialOrderedMultiplier
    exact spatialCoefficientL2_ae _ y
  have hM (w : List Space) (e : Space) (t : I) {x y : L} (h : IsSpatialWeakDerivative e x y) :
      IsSpatialWeakDerivative e (M w t x) (M w t y+M (e::w) t x) :=
    h.spatialOrderedMultiplier hC b hb w
  have e := eq_spatialMultiplierTraceProduct_of_ae_action (fun _ => C) M hM₀ hM U V hU hV hV₀
  have e₁ := eq_spatialMultiplierTraceProduct_of_ae_action (fun _ => C) M hM₀ hM U₁ V₁ hU₁ hV₁ hV₁₀
  intro w t
  rw [e,e₁]
  let Z (_ : List Space) : Trace T (L →L[ℝ] L) := 0
  have hMder (j : List Space) :
      HasDerivWithinAt (traceExtension hT (M j)) (Z j t) I t := by
    change HasDerivWithinAt (fun _ : ℝ => spatialOrderedMultiplier hC b hb j) 0 I t
    exact hasDerivWithinAt_const (t:ℝ) I (spatialOrderedMultiplier hC b hb j)
  have hz : spatialMultiplierTraceProduct Z U w t = 0 := by
    simp [Z,spatialMultiplierTraceProduct]
  simpa only [hz,add_zero] using spatialMultiplierTraceProduct_hasDerivWithinAt hT M Z U U₁ w t
    (fun j _ => hMder j) (fun j _ => hUt j t)

end ChaplyginBlowup.Acoustic
