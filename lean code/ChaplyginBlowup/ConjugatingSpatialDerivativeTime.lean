import ChaplyginBlowup.ConjugatingSpatialDerivativeTrace
import ChaplyginBlowup.FixedSpatialMultiplierTraceTime

/-! The prescribed conjugated spatial derivative commutes with time on
one trace and its actual strong rate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 23000000 in
theorem conjugatingSpatialDerivativeTrace_hasDerivWithinAt {T a R : ℝ}
    (hT : 0 ≤ T) (hR : 1 ≤ R) (i : Fin 3)
    (U U₁ V V₁ : List Space → Trace T EnergySpace)
    (u u₁ : Icc (0:ℝ) T → Space → AcousticFibre)
    (hu : ∀ t, ContDiff ℝ ∞ (u t)) (hu₁ : ∀ t, ContDiff ℝ ∞ (u₁ t))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t))
    (hU₁ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U₁ w t))
    (hV : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => V w t))
    (hV₁ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => V₁ w t))
    (hU₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t)
    (hU₁₀ : ∀ t, (U₁ [] t : Space → AcousticFibre) =ᵐ[volume] u₁ t)
    (hV₀ : ∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      fderiv ℝ (u t) x (axis i)-(conjugatingLogGradient a R x i) • u t x)
    (hV₁₀ : ∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      fderiv ℝ (u₁ t) x (axis i)-(conjugatingLogGradient a R x i) • u₁ t x)
    (hUt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (U w)) (U₁ w t) (Icc 0 T) t) :
    ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (V w)) (V₁ w t) (Icc 0 T) t := by
  obtain ⟨G,hG,hG₀,_⟩ := exists_conjugatingLogGradient_component_sobolevTrace (a := a) hT hR i U hU
  obtain ⟨G₁,hG₁,hG₁₀,_⟩ := exists_conjugatingLogGradient_component_sobolevTrace (a := a) hT hR i U₁ hU₁
  let g := conjugatingLogGradient a R
  let C := ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ AcousticFibre)).comp
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let c := C ∘ g
  have hg := conjugatingLogGradient_contDiff a (zero_lt_one.trans_le hR)
  have hc : ContDiff ℝ ∞ c := C.contDiff.comp hg
  obtain ⟨b,hb,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a (zero_lt_one.trans_le hR)
  have hcB (w : List Space) : ∃ B : ℝ, ∀ x, ‖orderedDerivative w c x‖ ≤ B := by
    refine ⟨‖C‖*b w,fun x => ?_⟩
    rw [orderedDerivative_map isOpen_univ w C hg.contDiffOn (mem_univ x)]
    exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb w x) (norm_nonneg _))
  have hGt := fixedSpatialMultiplierTrace_hasDerivWithinAt hT c hc hcB U U₁ G G₁
    hU hU₁ hG hG₁ hG₀ hG₁₀ hUt
  have hIdentity (A B Q : List Space → Trace T EnergySpace) (f : Icc (0:ℝ) T → Space → AcousticFibre)
      (hf : ∀ t, ContDiff ℝ ∞ (f t))
      (hA : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => A w t))
      (hB : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => B w t))
      (hQ : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => Q w t))
      (hA₀ : ∀ t, (A [] t : Space → AcousticFibre) =ᵐ[volume] f t)
      (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => (g x i) • A [] t x)
      (hQ₀ : ∀ t, (Q [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        fderiv ℝ (f t) x (axis i)-(g x i) • f t x) :
      Q = fun w => A (w++[axis i])-B w := by
    funext w
    apply ContinuousMap.ext
    intro t
    let X (l : List Space) := A (l++[axis i]) t-B l t
    have hX : HasSpatialWeakDerivativesTo w.length X := by
      intro l d hl
      have hk : (l++[axis i]).length < w.length+1 := by
        simpa only [List.length_append,List.length_singleton,Nat.add_lt_add_iff_right] using hl
      exact (hA (w.length+1) t (l++[axis i]) d hk).sub (hB w.length t l d hl)
    have hD : (A [axis i] t : Space → AcousticFibre) =ᵐ[volume] fun x => fderiv ℝ (f t) x (axis i) :=
      (hA 1 t).ae_eq_orderedDerivative_of_smoothBase (hf t) (hA₀ t) [axis i] (by simp)
    have hBase : Q [] t = X [] := by
      apply Lp.ext
      filter_upwards [hQ₀ t,hA₀ t,hB₀ t,hD,Lp.coeFn_sub (A [axis i] t) (B [] t)] with x hq ha hb hd hs
      change Q [] t x = (A [axis i] t-B [] t) x
      change (A [axis i] t-B [] t) x = A [axis i] t x-B [] t x at hs
      rw [hs,hb,ha,hd,hq]
    exact (hQ w.length t).eq_of_base hX hBase w le_rfl le_rfl
  have e := hIdentity U G V u hu hU hG hV hU₀ hG₀ hV₀
  have e₁ := hIdentity U₁ G₁ V₁ u₁ hu₁ hU₁ hG₁ hV₁ hU₁₀ hG₁₀ hV₁₀
  intro w t
  rw [e,e₁]
  exact (hUt (w++[axis i]) t).sub (hGt w t)

end ChaplyginBlowup.Acoustic
