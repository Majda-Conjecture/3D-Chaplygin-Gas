import ChaplyginBlowup.ScaledSoundBilinearNewtonCost
import ChaplyginBlowup.ScaledSoundSymmetricQuadraticSource
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalReadout
import ChaplyginBlowup.ScaledSoundCoherentPhysicalTimeLayers

/-! The finite-base bilinear map and all of its higher source estimates
act on the same two physical inputs and the same residual trace. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

private def coherentBilinearNewtonConstant (b : ℕ) (hb : 5 ≤ b) : ℝ :=
  Classical.choose (exists_scaledSoundBilinearSource_with_NewtonCost b hb)

private theorem coherentBilinearNewtonConstant_one_le (b : ℕ) (hb : 5 ≤ b) :
    1 ≤ coherentBilinearNewtonConstant b hb :=
  (Classical.choose_spec (exists_scaledSoundBilinearSource_with_NewtonCost b hb)).1

private theorem coherentBilinearNewtonBound (b : ℕ) (hb : 5 ≤ b) :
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
        ‖S‖ ≤ Real.exp (coherentBilinearNewtonConstant b hb*G*((m:ℝ)+1)^2+coherentBilinearNewtonConstant b hb*((m:ℝ)+1)^6)*
          max (‖Uj‖*‖Vb‖) (‖Ub‖*‖Vj‖) :=
  (Classical.choose_spec (exists_scaledSoundBilinearSource_with_NewtonCost b hb)).2

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 19500000 in
theorem exists_scaledSoundBilinearReadouts_with_NewtonCost (b : ℕ) (hb : 5 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T a R G freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq), 1 ≤ G → Real.log freq ≤ G →
        0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      let hp := zero_lt_one.trans_le hf
      ∀ (U V B : Trace T EnergySpace),
      (∀ (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre),
        Continuous u → ContDiff ℝ ∞ v →
        (U t : Space → AcousticFibre) =ᵐ[volume] u →
        (V t : Space → AcousticFibre) =ᵐ[volume] v →
        (B t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v) →
      ∀ (A D : ∀ m, ScaledSoundCorrectionSpace hT.le hp (b+m)),
      (∀ m, scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 (b+m) (A m) = U) →
      (∀ m, scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 (b+m) (D m) = V) →
      ∃ S : ∀ m, ScaledSoundSourceSpace hT.le hp (b+m),
        (∀ m, scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 1 (b+m) (S m) = B) ∧
        ∀ m, ‖S m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
          (‖A (m+1)‖*‖D 0‖+‖A 0‖*‖D (m+1)‖) := by
  let C := coherentBilinearNewtonConstant b hb
  have hC : 1 ≤ C := coherentBilinearNewtonConstant_one_le b hb
  refine ⟨C,hC,?_⟩
  intro T a R G freq hT hf hG hLog ha ha' hR hp U V B hB A D hA hD
  let YInput := exists_allOrderTimeLayers_of_scaledSlabSobolevLifts
    (T := T) (freq := freq) (E := AcousticFibre) hT hp 2 b U A hA
  let ZInput := exists_allOrderTimeLayers_of_scaledSlabSobolevLifts
    (T := T) (freq := freq) (E := AcousticFibre) hT hp 2 b V D hD
  let Y := Classical.choose YInput
  let Z := Classical.choose ZInput
  have hY : Y 0 [] = U := (Classical.choose_spec YInput).1
  have hZ : Z 0 [] = V := (Classical.choose_spec ZInput).1
  have hYW := (Classical.choose_spec YInput).2.1
  have hZW := (Classical.choose_spec ZInput).2.1
  have hYT := (Classical.choose_spec YInput).2.2.1
  have hZT := (Classical.choose_spec ZInput).2.2.1
  let UReadout := exists_allSpatial_boundedSobolevTimeRepresentatives
    (T := T) (E := AcousticFibre) (Y 0) (hYW 0)
  let VReadout := exists_allSpatial_boundedSobolevTimeRepresentatives
    (T := T) (E := AcousticFibre) (Z 0) (hZW 0)
  let u := Classical.choose UReadout
  let v := Classical.choose VReadout
  have hu₀ := (Classical.choose_spec UReadout).1
  have hv₀ := (Classical.choose_spec VReadout).1
  have hu := (Classical.choose_spec UReadout).2
  have hv := (Classical.choose_spec VReadout).2
  have hReadY (m : ℕ) : scaledSoundCorrectionOfTimeLayers hT.le hp (b+m) Y hYW hYT = A m :=
    scaledSoundCorrectionOfTimeLayers_eq_of_baseTrace hT hp (b+m) Y hYW hYT (A m)
      ((hA m).trans hY.symm)
  have hReadZ (m : ℕ) : scaledSoundCorrectionOfTimeLayers hT.le hp (b+m) Z hZW hZT = D m :=
    scaledSoundCorrectionOfTimeLayers_eq_of_baseTrace hT hp (b+m) Z hZW hZT (D m)
      ((hD m).trans hZ.symm)
  have hS (m : ℕ) : ∃ S : ScaledSoundSourceSpace hT.le hp (b+m),
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 1 (b+m) S = B ∧
      ‖S‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
        (‖A (m+1)‖*‖D 0‖+‖A 0‖*‖D (m+1)‖) := by
    let hSource := coherentBilinearNewtonBound b hb (a := a) (R := R) hT hf hG hLog ha ha' hR m Y Z hYW hZW hYT hZT
      (fun t x => u [] t x) (fun t x => v [] t x) (hu []) (hv []) (hu₀ []) (hv₀ [])
    let S := hSource.choose
    have hS₀ := hSource.choose_spec.1
    have hNorm := hSource.choose_spec.2
    have hA₀ := hReadY 0
    have hD₀ := hReadZ 0
    change scaledSoundCorrectionOfTimeLayers hT.le hp b Y hYW hYT = A 0 at hA₀
    change scaledSoundCorrectionOfTimeLayers hT.le hp b Z hZW hZT = D 0 at hD₀
    have hAj := hReadY (m+1)
    have hDj := hReadZ (m+1)
    change scaledSoundCorrectionOfTimeLayers hT.le hp (b+m+1) Y hYW hYT = A (m+1) at hAj
    change scaledSoundCorrectionOfTimeLayers hT.le hp (b+m+1) Z hZW hZT = D (m+1) at hDj
    change ‖S‖ ≤ _ * max
      (‖scaledSoundCorrectionOfTimeLayers hT.le hp (b+m+1) Y hYW hYT‖*
        ‖scaledSoundCorrectionOfTimeLayers hT.le hp b Z hZW hZT‖)
      (‖scaledSoundCorrectionOfTimeLayers hT.le hp b Y hYW hYT‖*
        ‖scaledSoundCorrectionOfTimeLayers hT.le hp (b+m+1) Z hZW hZT‖) at hNorm
    have hLeft : (‖scaledSoundCorrectionOfTimeLayers hT.le hp (b+m+1) Y hYW hYT‖*
        ‖scaledSoundCorrectionOfTimeLayers hT.le hp b Z hZW hZT‖) = ‖A (m+1)‖*‖D 0‖ :=
      congrArg₂ (fun x y : ℝ => x*y) (congrArg norm hAj) (congrArg norm hD₀)
    have hRight : (‖scaledSoundCorrectionOfTimeLayers hT.le hp b Y hYW hYT‖*
        ‖scaledSoundCorrectionOfTimeLayers hT.le hp (b+m+1) Z hZW hZT‖) = ‖A 0‖*‖D (m+1)‖ :=
      congrArg₂ (fun x y : ℝ => x*y) (congrArg norm hA₀) (congrArg norm hDj)
    have hNorm' := hNorm.trans_eq (congrArg
      (fun s : ℝ => Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*s) (congrArg₂ max hLeft hRight))
    refine ⟨S,?_,hNorm'.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))⟩
    · apply ContinuousMap.ext
      intro t
      rw [scaledSlabSobolevBaseTrace_apply]
      have huB : (U t : Space → AcousticFibre) =ᵐ[volume] u [] t :=
        hY ▸ hu₀ [] t
      have hvB : (V t : Space → AcousticFibre) =ᵐ[volume] v [] t :=
        hZ ▸ hv₀ [] t
      apply Lp.ext
      exact (hS₀ t).trans (hB t (u [] t) (v [] t) (hu [] t).continuous
        (hv [] t) huB hvB).symm
    · have h₁ : 0 ≤ ‖A (m+1)‖*‖D 0‖ := by positivity
      have h₂ : 0 ≤ ‖A 0‖*‖D (m+1)‖ := by positivity
      exact max_le (le_add_of_nonneg_right h₂) (le_add_of_nonneg_left h₁)
  choose S hSame hNorm using hS
  exact ⟨S,hSame,hNorm⟩

end ChaplyginBlowup.Acoustic
