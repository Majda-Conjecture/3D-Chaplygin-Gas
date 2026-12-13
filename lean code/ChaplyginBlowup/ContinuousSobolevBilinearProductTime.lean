import ChaplyginBlowup.OrderedPhysicalSobolevTimeDerivative
import ChaplyginBlowup.SpatialMultiplierWeakAndTimePaths
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.CoherentSpatialTraceJets

/-! Strong differentiation gives the two actual Leibniz terms of a
continuous Sobolev bilinear product, including the slab endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K L : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

set_option maxHeartbeats 13000000 in
theorem eq_spatialMultiplierTraceProduct_of_ae_action {T : ℝ}
    (B : Icc (0:ℝ) T → Space → L →L[ℝ] L)
    (Q : List Space → Trace T (HilbertSpatialL2 L →L[ℝ] HilbertSpatialL2 L))
    (hQ₀ : ∀ t y, (Q [] t y : Space → L) =ᵐ[volume] fun x => B t x (y x))
    (hQ : ∀ w e (t : Icc (0:ℝ) T) {y y' : HilbertSpatialL2 L}, IsSpatialWeakDerivative e y y' →
      IsSpatialWeakDerivative e (Q w t y) (Q w t y'+Q (e::w) t y))
    (V S : List Space → Trace T (HilbertSpatialL2 L))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t))
    (hS₀ : ∀ t, (S [] t : Space → L) =ᵐ[volume] fun x => B t x (V [] t x)) :
    S = spatialMultiplierTraceProduct Q V := by
  funext w
  apply ContinuousMap.ext
  intro t
  obtain ⟨G,hG,hGs⟩ := exists_spatialMultiplierTraceProduct Q V
    (fun w e _ s _ _ h => hQ w e s h) (hV w.length)
  have hBase : S [] t = G [] t := by
    have hGnil : G [] t = spatialMultiplierTraceProduct Q V [] t := hG [] t
    rw [hGnil,show spatialMultiplierTraceProduct Q V [] t = Q [] t (V [] t) by
      simp [spatialMultiplierTraceProduct,derivativePartitions]]
    exact Lp.ext ((hS₀ t).trans (hQ₀ t (V [] t)).symm)
  exact ((hS w.length t).eq_of_base (hGs t) hBase w le_rfl le_rfl).trans (hG w t)

set_option maxHeartbeats 27000000 in
theorem continuousSobolevBilinearProduct_hasDerivWithinAt {T : ℝ} (hT : 0 < T)
    (P : K →L[ℝ] L →L[ℝ] L)
    (A A₁ : List Space → Trace T (HilbertSpatialL2 K))
    (U U₁ W W₁ W₂ : List Space → Trace T (HilbertSpatialL2 L))
    (a a₁ : Icc (0:ℝ) T → Space → K)
    (ha : ∀ t, ContDiff ℝ ∞ (a t)) (ha₁ : ∀ t, ContDiff ℝ ∞ (a₁ t))
    (hA : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => A w t))
    (hA₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => A₁ w t))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hU₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U₁ w t))
    (hW : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t))
    (hW₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => W₁ w t))
    (hW₂ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => W₂ w t))
    (hAt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (A w)) (A₁ w t) (Icc 0 T) t)
    (hUt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (U w)) (U₁ w t) (Icc 0 T) t)
    (hA₀ : ∀ t, (A [] t : Space → K) =ᵐ[volume] a t)
    (hA₁₀ : ∀ t, (A₁ [] t : Space → K) =ᵐ[volume] a₁ t)
    (hW₀ : ∀ t, (W [] t : Space → L) =ᵐ[volume] fun x => P (a t x) (U [] t x))
    (hW₁₀ : ∀ t, (W₁ [] t : Space → L) =ᵐ[volume] fun x => P (a t x) (U₁ [] t x))
    (hW₂₀ : ∀ t, (W₂ [] t : Space → L) =ᵐ[volume] fun x => P (a₁ t x) (U [] t x)) :
    ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (W w))
      (W₁ w t+W₂ w t) (Icc 0 T) t := by
  let I := Icc (0:ℝ) T
  let C (t : I) (x : Space) := P (a t x)
  let D (t : I) (x : Space) := P (a₁ t x)
  have hC (t : I) : ContDiff ℝ ∞ (C t) := P.contDiff.comp (ha t)
  have hD (t : I) : ContDiff ℝ ∞ (D t) := P.contDiff.comp (ha₁ t)
  have hCW (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n C :=
    (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (Nat.le_refl (n+2))
      A a ha (hA (n+2)) hA₀).map P ha
  have hDW (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n D :=
    (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (Nat.le_refl (n+2))
      A₁ a₁ ha₁ (hA₁ (n+2)) hA₁₀).map P ha₁
  have hCt (w : List Space) (t : I) (x : Space) :
      HasDerivWithinAt (fun s => orderedDerivative w (C (projIcc 0 T hT.le s)) x)
        (orderedDerivative w (D t) x) I t := by
    have h := hasDerivWithinAt_orderedPhysicalSobolevWords hT A A₁ hA hA₁ hAt a a₁ ha ha₁ hA₀ hA₁₀ w t x
    have e (s : I) : orderedDerivative w (C s) x = P (orderedDerivative w (a s) x) :=
      orderedDerivative_map isOpen_univ w P (ha s).contDiffOn (mem_univ x)
    have e' : orderedDerivative w (D t) x = P (orderedDerivative w (a₁ t) x) :=
      orderedDerivative_map isOpen_univ w P (ha₁ t).contDiffOn (mem_univ x)
    simp only [e,e']
    change HasDerivWithinAt (⇑P ∘ fun s => orderedDerivative w (a (projIcc 0 T hT.le s)) x)
      (P (orderedDerivative w (a₁ t) x)) I t
    exact P.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) h
  obtain ⟨M,N,hM₀,hN₀,hMt,hM,hN⟩ := exists_spatialMultiplierTrace_with_timeDerivative hT C D hC hD hCW hDW hCt
  have e := eq_spatialMultiplierTraceProduct_of_ae_action C M (by simpa only [orderedDerivative] using hM₀ []) hM U W hU hW hW₀
  have e₁ := eq_spatialMultiplierTraceProduct_of_ae_action C M (by simpa only [orderedDerivative] using hM₀ []) hM U₁ W₁ hU₁ hW₁ hW₁₀
  have e₂ := eq_spatialMultiplierTraceProduct_of_ae_action D N (by simpa only [orderedDerivative] using hN₀ []) hN U W₂ hU hW₂ hW₂₀
  intro w t
  rw [e,e₁,e₂]
  exact spatialMultiplierTraceProduct_hasDerivWithinAt hT.le M N U U₁ w t
    (fun j _ => hMt j t) (fun j _ => hUt j t)

end ChaplyginBlowup.Acoustic
