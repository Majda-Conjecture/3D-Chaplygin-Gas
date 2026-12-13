import ChaplyginBlowup.ConjugatingWeightReciprocalTrace
import ChaplyginBlowup.ContinuousSobolevBilinearProduct
import ChaplyginBlowup.ConjugatingSpatialDerivativeBudget

/-! An actual weighted principal product has one derivative and only
one high Sobolev factor. The fixed reciprocal weight costs no order. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 28000000 in
theorem exists_weightedSoundPrincipalProductTrace :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T a R : ℝ}, 0 ≤ T → 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ (i : Fin 3) (u v : Icc (0:ℝ) T → Space → AcousticFibre)
        (U V : List Space → Trace T EnergySpace),
      (∀ t, ContDiff ℝ ∞ (u t)) → (∀ t, ContDiff ℝ ∞ (v t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] v t) →
      ∃ J P W : List Space → Trace T EnergySpace,
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => J w t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => P w t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t)) ∧
        (∀ t, (J [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
          fderiv ℝ (v t) x (axis i)-(conjugatingLogGradient a R x i) • v t x) ∧
        (∀ t, (P [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
          soundPrincipal (axis i) (u t x) (J [] t x)) ∧
        (∀ t, (W [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
          (conjugatingWeight a R x)⁻¹ • P [] t x) ∧
        ∀ {b n : ℕ}, 3 ≤ b → b ≤ n →
          ‖spatialSobolevTraceSize W n‖ ≤ C*(2:ℝ)^(4*n)*(2:ℝ)^(4*(n+1)^3)*(2:ℝ)^(4*(n+1)^2)*
            max (‖spatialSobolevTraceSize U n‖*‖spatialSobolevTraceSize V (b+1)‖)
              (‖spatialSobolevTraceSize U b‖*‖spatialSobolevTraceSize V (n+1)‖) := by
  obtain ⟨C,hC,hProd⟩ := exists_continuousSobolevBilinearProduct_tame (K := AcousticFibre) (L := AcousticFibre)
  refine ⟨2*C,by positivity,?_⟩
  intro T a R hT ha ha' hR i u v U V hu hv hU hV hU₀ hV₀
  obtain ⟨J,hJ,hJ₀,hJN⟩ := exists_conjugatingSpatialDerivativeTrace (a := a) hT hR i V v hv hV hV₀
  obtain ⟨P,hP,hP₀,hPN⟩ := hProd hT u U J hu hU hJ hU₀ (soundPrincipal (axis i))
  obtain ⟨W,hW,hW₀,hWN⟩ := exists_conjugatingWeight_reciprocal_sobolevTrace hT ha ha' hR P hP
  refine ⟨J,P,W,hJ,hP,hW,hJ₀,hP₀,hW₀,?_⟩
  intro b n hb hbn
  let B := (2:ℝ)^(4*(n+1)^2)
  let Ah := ‖spatialSobolevTraceSize U n‖
  let Al := ‖spatialSobolevTraceSize U b‖
  let Vh := ‖spatialSobolevTraceSize V (n+1)‖
  let Vl := ‖spatialSobolevTraceSize V (b+1)‖
  let Z := max (Ah*Vl) (Al*Vh)
  have hAh : 0 ≤ Ah := norm_nonneg _
  have hAl : 0 ≤ Al := norm_nonneg _
  have hVl : 0 ≤ Vl := norm_nonneg _
  have hZ : 0 ≤ Z := (mul_nonneg hAh hVl).trans (le_max_left _ _)
  have haAbs : |a| ≤ (3:ℝ)/2 := by rwa [abs_of_nonneg ha]
  have hBound (m : ℕ) (hm : m ≤ n) : ‖spatialSobolevTraceSize J m‖ ≤ B*‖spatialSobolevTraceSize V (m+1)‖ :=
    (hJN m).trans (mul_le_mul_of_nonneg_right
      ((conjugatingSpatialDerivativeFactor_le_pow haAbs hR m).trans (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) 2)))) (norm_nonneg _))
  have hA : Ah*‖spatialSobolevTraceSize J b‖ ≤ B*Z := by
    refine (mul_le_mul_of_nonneg_left (hBound b hbn) hAh).trans ?_
    rw [mul_left_comm Ah B]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hB : Al*‖spatialSobolevTraceSize J n‖ ≤ B*Z := by
    refine (mul_le_mul_of_nonneg_left (hBound n le_rfl) hAl).trans ?_
    rw [mul_left_comm Al B]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hAxis : ‖soundPrincipal (axis i)‖ ≤ 2 := by
    simpa [axis] using soundPrincipal_norm_le (axis i)
  have hP' : ‖spatialSobolevTraceSize P n‖ ≤ (2:ℝ)^(2*n)*C*2*(B*Z) := calc
    _ ≤ (2:ℝ)^(2*n)*C*‖soundPrincipal (axis i)‖*(B*Z) :=
      (hPN hb hbn).trans (mul_le_mul_of_nonneg_left (max_le hA hB) (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAxis (by positivity))
      (mul_nonneg (by positivity) hZ)
  refine (hWN n).trans ((mul_le_mul_of_nonneg_left hP' (by positivity)).trans_eq ?_)
  rw [show 4*n = 2*n+2*n by omega,pow_add]
  dsimp only [B]
  ring

end ChaplyginBlowup.Acoustic
