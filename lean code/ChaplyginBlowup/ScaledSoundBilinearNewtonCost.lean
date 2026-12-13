import ChaplyginBlowup.ScaledSoundBilinearTimeLayerReadout
import ChaplyginBlowup.ScaledBilinearBudgetFromPhysicalCaps

/-! The actual ordered product has the manuscript's finite-order
exponential factor between its two scaled correction norms. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 9500000 in
theorem exists_scaledSoundBilinearSource_with_NewtonCost (b : ℕ) (hb : 5 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T a R G freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq), 1 ≤ G → Real.log freq ≤ G →
        0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ m : ℕ, let j := b+m
      ∀ (U V : Fin 3 → List Space → Trace T EnergySpace)
        (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
        (hV : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => V i w t))
        (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
        (hVt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (V i.castSucc w)) (V i.succ w t) (Icc 0 T) t)
        (u v : Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ t, ContDiff ℝ ∞ (u t)) → (∀ t, ContDiff ℝ ∞ (v t)) →
      (∀ t, (U 0 [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
      (∀ t, (V 0 [] t : Space → AcousticFibre) =ᵐ[volume] v t) →
      let hp := zero_lt_one.trans_le hf
      let Uj := scaledSoundCorrectionOfTimeLayers hT.le hp (j+1) U hU hUt
      let Ub := scaledSoundCorrectionOfTimeLayers hT.le hp b U hU hUt
      let Vj := scaledSoundCorrectionOfTimeLayers hT.le hp (j+1) V hV hVt
      let Vb := scaledSoundCorrectionOfTimeLayers hT.le hp b V hV hVt
      ∃ S : ScaledSoundSourceSpace hT.le hp j,
        (∀ t, (scaledSlabSobolevValue (K := AcousticFibre) hT.le hp 1 j t S : Space → AcousticFibre) =ᵐ[volume]
          fun x => -(∑ i : Fin 3, (conjugatingWeight a R x)⁻¹ • soundPrincipal (axis i) (u t x)
            (fderiv ℝ (v t) x (axis i)-(conjugatingLogGradient a R x i) • v t x))) ∧
        ‖S‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
          max (‖Uj‖*‖Vb‖) (‖Ub‖*‖Vj‖) := by
  obtain ⟨C,hC,hCost⟩ :=
    Newton.exists_scaledBilinearBudget_of_physicalCaps physicalSoundBilinearSourceConstant_pos.le b
  refine ⟨C,hC,?_⟩
  intro T a R G freq hT hf hG hLog ha ha' hR m j U V hU hV hUt hVt u v hu hv hu₀ hv₀ hp Uj Ub Vj Vb
  have hj : b ≤ j := Nat.le_add_right b m
  let W := exists_scaledSoundBilinearSource_of_timeLayers hT hf ha ha' hR hb hj U V hU hV hUt hVt u v hu hv hu₀ hv₀
  let S := Classical.choose W
  have hS := Classical.choose_spec W
  refine ⟨S,hS.1,?_⟩
  exact hCost hG hf hLog m (norm_nonneg Uj) (norm_nonneg Ub) (norm_nonneg Vj) (norm_nonneg Vb) hS.2

end ChaplyginBlowup.Acoustic
