import ChaplyginBlowup.WeightedSoundPrincipalProductTrace
import ChaplyginBlowup.ConjugatingSpatialDerivativeTime
import ChaplyginBlowup.ConjugatingWeightReciprocalTraceTime

/-! The first strong time derivative of one directional quadratic product
has the two Leibniz terms from the actual increments and no weight rate. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 34000000 in
theorem exists_weightedSoundPrincipalProductTrace_with_timeDerivative :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T a R : ℝ} (hT : 0 < T), 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ (i : Fin 3) (u u₁ v v₁ : Icc (0:ℝ) T → Space → AcousticFibre)
        (U U₁ V V₁ : List Space → Trace T EnergySpace),
      (∀ t, ContDiff ℝ ∞ (u t)) → (∀ t, ContDiff ℝ ∞ (u₁ t)) →
      (∀ t, ContDiff ℝ ∞ (v t)) → (∀ t, ContDiff ℝ ∞ (v₁ t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U₁ w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V₁ w t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
      (∀ t, (U₁ [] t : Space → AcousticFibre) =ᵐ[volume] u₁ t) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] v t) →
      (∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume] v₁ t) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U w)) (U₁ w t) (Icc 0 T) t) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (V w)) (V₁ w t) (Icc 0 T) t) →
      let product (X Y : Icc (0:ℝ) T → Space → AcousticFibre) (t : Icc (0:ℝ) T) (x : Space) :=
        (conjugatingWeight a R x)⁻¹ • soundPrincipal (axis i) (X t x)
          (fderiv ℝ (Y t) x (axis i)-(conjugatingLogGradient a R x i) • Y t x)
      let budget (X Y : List Space → Trace T EnergySpace) (b n : ℕ) :=
        C*(2:ℝ)^(4*n)*(2:ℝ)^(4*(n+1)^3)*(2:ℝ)^(4*(n+1)^2)*
          max (‖spatialSobolevTraceSize X n‖*‖spatialSobolevTraceSize Y (b+1)‖)
            (‖spatialSobolevTraceSize X b‖*‖spatialSobolevTraceSize Y (n+1)‖)
      ∃ W Wleft Wright : List Space → Trace T EnergySpace,
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Wleft w t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Wright w t)) ∧
        (∀ t, (W [] t : Space → AcousticFibre) =ᵐ[volume] product u v t) ∧
        (∀ t, (Wleft [] t : Space → AcousticFibre) =ᵐ[volume] product u₁ v t) ∧
        (∀ t, (Wright [] t : Space → AcousticFibre) =ᵐ[volume] product u v₁ t) ∧
        (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (W w))
          (Wleft w t+Wright w t) (Icc 0 T) t) ∧
        ∀ {b n : ℕ}, 3 ≤ b → b ≤ n →
          ‖spatialSobolevTraceSize W n‖ ≤ budget U V b n ∧
          ‖spatialSobolevTraceSize Wleft n‖ ≤ budget U₁ V b n ∧
          ‖spatialSobolevTraceSize Wright n‖ ≤ budget U V₁ b n := by
  obtain ⟨C,hC,hProd⟩ := exists_weightedSoundPrincipalProductTrace
  refine ⟨C,hC,?_⟩
  intro T a R hT ha ha' hR i u u₁ v v₁ U U₁ V V₁ hu hu₁ hv hv₁ hU hU₁ hV hV₁ hU₀ hU₁₀ hV₀ hV₁₀ hUt hVt
    product budget
  obtain ⟨J,P,W,hJ,hP,hW,hJ₀,hP₀,hW₀,hWN⟩ := hProd hT.le ha ha' hR i u v U V hu hv hU hV hU₀ hV₀
  obtain ⟨Jleft,Pleft,Wleft,hJl,hPl,hWl,hJl₀,hPl₀,hWl₀,hWlN⟩ :=
    hProd hT.le ha ha' hR i u₁ v U₁ V hu₁ hv hU₁ hV hU₁₀ hV₀
  obtain ⟨Jright,Pright,Wright,hJr,hPr,hWr,hJr₀,hPr₀,hWr₀,hWrN⟩ :=
    hProd hT.le ha ha' hR i u v₁ U V₁ hu hv₁ hU hV₁ hU₀ hV₁₀
  have hJlEq : Jleft = J := by
    funext w
    apply ContinuousMap.ext
    intro t
    exact (hJl w.length t).eq_of_base (hJ w.length t) (Lp.ext ((hJl₀ t).trans (hJ₀ t).symm)) w le_rfl le_rfl
  have hJt := conjugatingSpatialDerivativeTrace_hasDerivWithinAt hT.le hR i V V₁ J Jright
    v v₁ hv hv₁ hV hV₁ hJ hJr hV₀ hV₁₀ hJ₀ hJr₀ hVt
  have hPt := continuousSobolevBilinearProduct_hasDerivWithinAt hT (soundPrincipal (axis i))
    U U₁ J Jright P Pright Pleft u u₁ hu hu₁ hU hU₁ hJ hJr hP hPr hPl hUt hJt hU₀ hU₁₀
    hP₀ hPr₀ (by simpa only [hJlEq] using hPl₀)
  let Q (w : List Space) := Pright w+Pleft w
  let Y (w : List Space) := Wright w+Wleft w
  have hQ (m : ℕ) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (fun w => Q w t) :=
    fun w e hw => (hPr m t w e hw).add (hPl m t w e hw)
  have hY (m : ℕ) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (fun w => Y w t) :=
    fun w e hw => (hWr m t w e hw).add (hWl m t w e hw)
  have hY₀ (t : Icc (0:ℝ) T) : (Y [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => (conjugatingWeight a R x)⁻¹ • Q [] t x := by
    filter_upwards [hWr₀ t,hWl₀ t,Lp.coeFn_add (Wright [] t) (Wleft [] t),
      Lp.coeFn_add (Pright [] t) (Pleft [] t)] with x hr hl hr' hl'
    change (Wright [] t+Wleft [] t) x = (conjugatingWeight a R x)⁻¹ • (Pright [] t+Pleft [] t) x
    change (Wright [] t+Wleft [] t) x = Wright [] t x+Wleft [] t x at hr'
    change (Pright [] t+Pleft [] t) x = Pright [] t x+Pleft [] t x at hl'
    rw [hr',hl',hr,hl,smul_add]
  have hWt := conjugatingWeightReciprocalTrace_hasDerivWithinAt hT.le ha ha' hR P Q W Y
    hP hQ hW hY hW₀ hY₀ hPt
  refine ⟨W,Wleft,Wright,hW,hWl,hWr,?_,?_,?_,?_,?_⟩
  · intro t
    filter_upwards [hW₀ t,hP₀ t,hJ₀ t] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  · intro t
    filter_upwards [hWl₀ t,hPl₀ t,hJl₀ t] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  · intro t
    filter_upwards [hWr₀ t,hPr₀ t,hJr₀ t] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  · intro w t
    simpa only [Y,ContinuousMap.add_apply,add_comm (Wright w t) (Wleft w t)] using hWt w t
  · intro b n hb hbn
    exact ⟨hWN hb hbn,hWlN hb hbn,hWrN hb hbn⟩

end ChaplyginBlowup.Acoustic
