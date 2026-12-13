import ChaplyginBlowup.WeightedSoundBilinearTraceTime
import ChaplyginBlowup.ScaledSlabSobolevPhysicalNormComparison
import ChaplyginBlowup.ScaledSoundCorrectionFromPhysicalTraces

/-! The closed, actual bilinear source belongs to the Newton source space.
Both differentiated factors are controlled at their prescribed orders. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 42000000 in
theorem exists_scaledSoundBilinearSource_of_physicalTraces :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T a R freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq), 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ {b j : ℕ}, 3 ≤ b → b+2 ≤ j →
      ∀ (u u₁ v v₁ : Icc (0:ℝ) T → Space → AcousticFibre)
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


      ∀ {Uhi Ulo Vhi Vlo : ℝ},
      ‖spatialSobolevTraceSize U (j+1)‖ ≤ Uhi →
      ‖spatialSobolevTraceSize U₁ j‖ ≤ Uhi →
      ‖spatialSobolevTraceSize U (b+2)‖ ≤ Ulo →
      ‖spatialSobolevTraceSize U₁ (b+1)‖ ≤ Ulo →
      ‖spatialSobolevTraceSize V (j+1)‖ ≤ Vhi →
      ‖spatialSobolevTraceSize V₁ j‖ ≤ Vhi →
      ‖spatialSobolevTraceSize V (b+2)‖ ≤ Vlo →
      ‖spatialSobolevTraceSize V₁ (b+1)‖ ≤ Vlo →
      let B (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
        (conjugatingWeight a R x)⁻¹ • soundPrincipal (axis i) (u t x)
          (fderiv ℝ (v t) x (axis i)-(conjugatingLogGradient a R x i) • v t x)
      let H := C*(2:ℝ)^(5*j)*(2:ℝ)^(4*(j+1)^3)*(2:ℝ)^(4*(j+1)^2)
      ∃ S : ScaledSoundSourceSpace hT.le (zero_lt_one.trans_le hf) j,
        (∀ t, (scaledSlabSobolevValue (K := AcousticFibre) hT.le (zero_lt_one.trans_le hf) 1 j t S :
          Space → AcousticFibre) =ᵐ[volume] fun x => -(∑ i : Fin 3, B i t x)) ∧
        ‖S‖ ≤ angularFourierFactor*H*max (Uhi*Vlo) (Ulo*Vhi) := by
  obtain ⟨C,hC,hBilin⟩ := exists_weightedSoundBilinearTrace_with_timeDerivative
  refine ⟨2*C,by positivity,?_⟩
  intro T a R freq hT hf ha ha' hR b j hb hbj u u₁ v v₁ U U₁ V V₁ hu hu₁ hv hv₁ hU hU₁ hV hV₁
    hU₀ hU₁₀ hV₀ hV₁₀ hUt hVt Uhi Ulo Vhi Vlo hUh hU₁h hUl hU₁l hVh hV₁h hVl hV₁l B H
  obtain ⟨W,Q,hW,hQ,hW₀,_,hWt,hN⟩ :=
    hBilin hT ha ha' hR u u₁ v v₁ U U₁ V V₁ hu hu₁ hv hv₁ hU hU₁ hV hV₁ hU₀ hU₁₀ hV₀ hV₁₀ hUt hVt
  let Z := max (Uhi*Vlo) (Ulo*Vhi)
  let D (n : ℕ) := C*(2:ℝ)^(5*n)*(2:ℝ)^(4*(n+1)^3)*(2:ℝ)^(4*(n+1)^2)
  have hD (n : ℕ) : 0 ≤ D n := by positivity
  have hMono : Monotone D := by
    intro p q h
    apply mul_le_mul
    · apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h)) hC.le
      · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 3))
      · positivity
      · positivity
    · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2))
    · positivity
    · positivity
  have hZ : 0 ≤ Z := (mul_nonneg ((norm_nonneg _).trans hUh) ((norm_nonneg _).trans hVl)).trans (le_max_left _ _)
  have cap (X : List Space → Trace T EnergySpace) {m n : ℕ} {A : ℝ} (hm : m ≤ n)
      (h : ‖spatialSobolevTraceSize X n‖ ≤ A) : ‖spatialSobolevTraceSize X m‖ ≤ A :=
    (norm_spatialSobolevTraceSize_monotone X hm).trans h
  have bounds (m : ℕ) (_hm : m ≤ j) (X Y : List Space → Trace T EnergySpace)
      (hXh : ‖spatialSobolevTraceSize X m‖ ≤ Uhi)
      (hXl : ‖spatialSobolevTraceSize X b‖ ≤ Ulo)
      (hYh : ‖spatialSobolevTraceSize Y (m+1)‖ ≤ Vhi)
      (hYl : ‖spatialSobolevTraceSize Y (b+1)‖ ≤ Vlo) :
      max (‖spatialSobolevTraceSize X m‖*‖spatialSobolevTraceSize Y (b+1)‖)
        (‖spatialSobolevTraceSize X b‖*‖spatialSobolevTraceSize Y (m+1)‖) ≤ Z :=
    max_le
      ((mul_le_mul hXh hYl (norm_nonneg _) ((norm_nonneg _).trans hXh)).trans (le_max_left _ _))
      ((mul_le_mul hXl hYh (norm_nonneg _) ((norm_nonneg _).trans hXl)).trans (le_max_right _ _))
  have hW' : ‖spatialSobolevTraceSize W j‖ ≤ H*Z := by
    refine (hN hb (show b ≤ j by omega)).1.trans ?_
    change D j*max _ _ ≤ H*Z
    have hM := bounds j le_rfl U V (cap U (by omega) hUh) (cap U (by omega) hUl)
      hVh (cap V (by omega) hVl)
    refine (mul_le_mul_of_nonneg_left hM (hD j)).trans ?_
    have he : H = 2*D j := by simp only [H,D]; ring
    rw [he,mul_assoc]
    linarith only [mul_nonneg (hD j) hZ]
  have hQ' : ‖spatialSobolevTraceSize Q (j-1)‖ ≤ H*Z := by
    refine (hN (n := j-1) hb (by omega)).2.trans ?_
    change D (j-1)*(_+_) ≤ H*Z
    have hML := bounds (j-1) (by omega) U₁ V (cap U₁ (by omega) hU₁h) (cap U₁ (by omega) hU₁l)
      (cap V (by omega) hVh) (cap V (by omega) hVl)
    have hMR := bounds (j-1) (by omega) U V₁ (cap U (by omega) hUh) (cap U (by omega) hUl)
      (cap V₁ (by omega) hV₁h) hV₁l
    calc
      _ ≤ D (j-1)*(Z+Z) := mul_le_mul_of_nonneg_left (add_le_add hML hMR) (hD _)
      _ ≤ D j*(Z+Z) := mul_le_mul_of_nonneg_right (hMono (by omega)) (add_nonneg hZ hZ)
      _ = _ := by simp only [H,D]; ring
  let A : Fin 2 → List Space → Trace T EnergySpace := Fin.cases W (fun _ => Q)
  have hA (i : Fin 2) (m : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo m (fun w => A i w t) := by
    fin_cases i
    · exact hW m t
    · exact hQ m t
  have hAt (i : Fin 1) (w : List Space) (t : Icc (0:ℝ) T) (_ : w.length ≤ j-i.succ.val) :
      HasDerivWithinAt (traceExtension hT.le (A i.castSucc w)) (A i.succ w t) (Icc 0 T) t := by
    fin_cases i
    exact hWt w t
  have hAq (i : Fin 2) : ‖spatialSobolevTraceSize (A i) (j-i.val)‖ ≤ H*Z := by
    fin_cases i
    · exact hW'
    · exact hQ'
  let S := scaledSlabSobolevOfPhysicalTraces hT.le (zero_lt_one.trans_le hf) 1 j A hA hAt
  refine ⟨S,?_,?_⟩
  · intro t
    rw [show scaledSlabSobolevValue (K := AcousticFibre) hT.le (zero_lt_one.trans_le hf) 1 j t S = W [] t
      from scaledSlabSobolevValue_ofPhysicalTraces hT.le (zero_lt_one.trans_le hf) 1 j A hA hAt t]
    exact hW₀ t
  · refine (norm_scaledSlabSobolevOfPhysicalTraces_le_of_timeLayers hT.le hf
      ((norm_nonneg _).trans hW') 1 j A hA hAt hAq).trans_eq ?_
    ring

end ChaplyginBlowup.Acoustic
