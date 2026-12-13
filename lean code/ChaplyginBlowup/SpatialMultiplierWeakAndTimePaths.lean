import ChaplyginBlowup.BoundedSpatialPathTimeDerivative
import ChaplyginBlowup.BoundedSpatialMultiplierTimeDerivative
import ChaplyginBlowup.SpatialMultiplierTraceProductTimeDerivative

/-! Ordered spatial multiplication and strong time differentiation act on
the same bounded physical coefficient, up to both time endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 10000000 in
theorem exists_spatialMultiplierTrace_with_timeDerivative {T : ℝ} (hT : 0 < T)
    (A A₁ : Icc (0:ℝ) T → Space → K →L[ℝ] K)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (hA₁ : ∀ t, ContDiff ℝ ∞ (A₁ t))
    (hW : ∀ n, HasContinuousBoundedSpatialDerivativesTo n A)
    (hW₁ : ∀ n, HasContinuousBoundedSpatialDerivativesTo n A₁)
    (hD : ∀ (w : List Space) (t : Icc (0:ℝ) T) x,
      HasDerivWithinAt (fun s => orderedDerivative w (A (projIcc 0 T hT.le s)) x)
        (orderedDerivative w (A₁ t) x) (Icc 0 T) t) :
    ∃ (M M₁ : List Space → Trace T (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)),
      (∀ w t u, (M w t u : Space → K) =ᵐ[volume] fun x => orderedDerivative w (A t) x (u x)) ∧
      (∀ w t u, (M₁ w t u : Space → K) =ᵐ[volume] fun x => orderedDerivative w (A₁ t) x (u x)) ∧
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (M w)) (M₁ w t) (Icc 0 T) t) ∧
      (∀ w e (t : Icc (0:ℝ) T) {u v : HilbertSpatialL2 K}, IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (M w t u) (M w t v+M (e::w) t u)) ∧
      ∀ w e (t : Icc (0:ℝ) T) {u v : HilbertSpatialL2 K}, IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (M₁ w t u) (M₁ w t v+M₁ (e::w) t u) := by
  choose C hCc hCe using fun w : List Space => hW w.length w le_rfl
  choose C₁ hC₁c hC₁e using fun w : List Space => hW₁ w.length w le_rfl
  let F (w : List Space) : Trace T (Space →ᵇ (K →L[ℝ] K)) := ⟨C w,hCc w⟩
  let G (w : List Space) : Trace T (Space →ᵇ (K →L[ℝ] K)) := ⟨C₁ w,hC₁c w⟩
  let M (w : List Space) := (boundedHilbertSpatialMultiplier (K := K)).compLeftContinuous ℝ (Icc 0 T) (F w)
  let M₁ (w : List Space) := (boundedHilbertSpatialMultiplier (K := K)).compLeftContinuous ℝ (Icc 0 T) (G w)
  have hRep (H : Icc (0:ℝ) T → Space → K →L[ℝ] K)
      (C' : List Space → Trace T (Space →ᵇ (K →L[ℝ] K)))
      (hC' : ∀ w t x, C' w t x = orderedDerivative w (H t) x) (w : List Space)
      (t : Icc (0:ℝ) T) (u : HilbertSpatialL2 K) :
      (boundedHilbertSpatialMultiplier (C' w t) u : Space → K) =ᵐ[volume]
        fun x => orderedDerivative w (H t) x (u x) := by
    filter_upwards [boundedHilbertSpatialMultiplier_ae (C' w t) u] with x hx
    rw [hx,hC']
  have hM : ∀ w t u, (M w t u : Space → K) =ᵐ[volume]
      fun x => orderedDerivative w (A t) x (u x) := hRep A F hCe
  have hM₁ : ∀ w t u, (M₁ w t u : Space → K) =ᵐ[volume]
      fun x => orderedDerivative w (A₁ t) x (u x) := hRep A₁ G hC₁e
  have hWeak (H : Icc (0:ℝ) T → Space → K →L[ℝ] K)
      (hS : ∀ t, ContDiff ℝ ∞ (H t)) (hH : ∀ n, HasContinuousBoundedSpatialDerivativesTo n H)
      (N : List Space → Trace T (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K))
      (hN : ∀ w t u, (N w t u : Space → K) =ᵐ[volume] fun x => orderedDerivative w (H t) x (u x))
      (w : List Space) (e : Space) (t : Icc (0:ℝ) T) {u v : HilbertSpatialL2 K}
      (hu : IsSpatialWeakDerivative e u v) :
      IsSpatialWeakDerivative e (N w t u) (N w t v+N (e::w) t u) := by
    obtain ⟨b,hb,_⟩ := exists_uniformSpatialDerivativeCaps_of_continuousBoundedSpatialDerivatives
      hT.le hH
    have he (l : List Space) (q : HilbertSpatialL2 K) :
        N l t q = spatialOrderedMultiplier (hS t) b (hb t) l q := by
      refine Lp.ext ((hN l t q).trans ?_)
      symm
      unfold spatialOrderedMultiplier
      exact spatialCoefficientL2_ae _ q
    rw [he w u,he w v,he (e::w) u]
    exact hu.spatialOrderedMultiplier (hS t) b (hb t) w
  refine ⟨M,M₁,hM,hM₁,?_,hWeak A hA hW M hM,hWeak A₁ hA₁ hW₁ M₁ hM₁⟩
  intro w t
  have hPoint (s : Icc (0:ℝ) T) (x : Space) :
      HasDerivWithinAt (fun r => (traceExtension (E := Space →ᵇ (K →L[ℝ] K)) hT.le (F w) r) x)
        (G w s x) (Icc 0 T) s := by
    simpa only [F,G,traceExtension,ContinuousMap.coe_mk,hCe,hC₁e] using hD w s x
  have hStrong := boundedSpatialPath_hasDerivWithinAt_of_pointwise hT (F w) (G w) hPoint t
  let L := boundedHilbertSpatialMultiplier (K := K)
  let f := traceExtension (E := Space →ᵇ (K →L[ℝ] K)) hT.le (F w)
  have hLift : HasFDerivAt (⇑L) L (f t) := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (x := f t) L
  have hDeriv := HasFDerivAt.comp_hasFDerivWithinAt (𝕜 := ℝ) (f := f) (g := ⇑L)
    (f' := toSpanSingleton ℝ (G w t)) (g' := L) (s := Icc 0 T) (t:ℝ) hLift hStrong.hasFDerivWithinAt
  change HasDerivWithinAt (⇑L ∘ f) (L (G w t)) (Icc 0 T) t
  simpa only [ContinuousLinearMap.comp_apply,toSpanSingleton_apply,one_smul] using hDeriv.hasDerivWithinAt

end ChaplyginBlowup.Acoustic
