import ChaplyginBlowup.SeedFirstAmplitudeOnSlab
import ChaplyginBlowup.SeedFirstAmplitudeTimeRate
import ChaplyginBlowup.SeedNormalUniformBounds
import ChaplyginBlowup.SoundMeanPreparedGevreySlab

/-! Apply the normal and amplitude estimates to a first profile that
was already chosen on the prepared Cauchy solution. This keeps the
same profile when it is used in the second mean equation. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 26000000 in
theorem exists_seedFirstAmplitude_bounds_of_preparedProfiles (b : ℕ) {τ₀ r M A : ℝ}
    (hτ₀ : 0 ≤ τ₀) (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ C Q Cₜ Qₜ Cn Rn P : ℝ, 0 < C ∧ 0 < Q ∧ 0 < Cₜ ∧ 0 < Qₜ ∧ 0 ≤ Cn ∧ 0 < Rn ∧ 1 ≤ P ∧
      ∀ {T μ X₀ : ℝ} (hT : 0 < T), 0 < μ → μ*T ≤ τ₀ → 2 ≤ X₀ →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (w : Flow) (Z : Word → Trace T Cᵇ) (G D : Word → Trace T H),
          (∀ (t : I) x, w.v t x = (Z [] t x).snd) →
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
          (∀ l t, (G l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
          (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
            fun x => soundPhysicalRHS l (fun j => Z j t x)) →
          (∀ l, ∃ E : I → Cᵇ, (∀ t x, E t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (E t) I t) →
          (∀ (t : I) n, gevreyPartialNorm b n r (fun l => G l t) ≤ M*μ ∧
            gevreyPartialNorm b n r (fun l => D l t) ≤ A*μ^2) →
          ∀ {X m a : SpaceTime → Space} {B : ℝ} {K : Set Space}, IsCompact K →
          ContDiffOn ℝ ∞ (Function.uncurry w.v) S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ a S →
          SeedNormalGeometry T w X m →
          (∀ t ∈ I, ∀ x, B < ‖x‖ → w.v t x = 0) →
          (∀ t ∈ I, ∀ x ∉ K, a (t,x) = 0) →
          (∀ x, a (0,x) = (μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x)) • axis 1) →
          (∀ z ∈ S, fderivWithin ℝ a S z (1,w.v z.1 z.2) =
            amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (a z)) →
          (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) ∧
          ∀ t : I, SpatialGevreySup (fun x => m (t,x)) Cn Rn ∧
            SpatialGevreyL2 (fun x => a (t,x)) (C*μ) (Q*X₀^1000) ∧
            SpatialGevreyL2 (fun x => fderivWithin ℝ a S (t,x) (1,0))
              ((Cₜ*X₀^1000)*μ^2) (Qₜ*X₀^1000) := by
  obtain ⟨L,_,_,R,hL,_,_,hR,hCoeffs⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  let S₀ := max R r⁻¹
  have hS₀ : 0 < S₀ := hR.trans_le (le_max_left _ _)
  obtain ⟨Cn,Sn,P,hCn,hSn,hP,hNormal⟩ := exists_seedNormal_uniformBounds hL hM hS₀ hτ₀
  let Rn := max S₀ Sn
  have hRn : 0 < Rn := hS₀.trans_le (le_max_left _ _)
  obtain ⟨C,Q,hC,hQ,hAmp⟩ := exists_seedFirstAmplitude_slowTimeGevrey hL hCn hRn hP hτ₀
  obtain ⟨E,J,hE,hJ,hAmpₜ⟩ := exists_seedFirstAmplitude_timeRate hL hCn hRn hP
  let Cₜ := E*(1+Q)*C
  let Qₜ := J*(1+Q)
  refine ⟨C,Q,Cₜ,Qₜ,Cn,Rn,P,hC,hQ,by dsimp only [Cₜ]; positivity,
    by dsimp only [Qₜ]; positivity,hCn,hRn,hP,?_⟩
  intro T μ X₀ hT hμ hSlow hX₀ I S w Z G D hVread hSpace hG hD hTime hBase X m a B K hK hv hm ha
    hGeo hvOff haOff ha₀ hMat
  obtain ⟨_,_,_,_,hZSup,_,_,_⟩ := hCoeffs hT hμ Z G D hSpace hG hD hTime hBase
  have hBud (t : I) : SpatialGevreySup (Z [] t : Space → AcousticFibre) (L*μ) S₀ ∧
      SpatialGevreyL2 (Z [] t : Space → AcousticFibre) (M*μ) S₀ := by
    have hSup : SpatialGevreySup (Z [] t : Space → AcousticFibre) (L*μ) S₀ :=
      spatialGevreySup_mono (mul_nonneg hL.le hμ.le) hR.le le_rfl (le_max_left R r⁻¹) (hZSup t).1
    have hL2 := spatialGevreyL2_of_physicalWords b hr _ (fun l => G l t) (fun l => (hG l t).trans
      (Eventually.of_forall (congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hSpace j t y) l))))
      (fun n => (hBase t n).1)
    exact ⟨hSup,spatialGevreyL2_mono (mul_nonneg hM.le hμ.le) (inv_nonneg.mpr hr.le) le_rfl
      (le_max_right _ _) hL2⟩
  obtain ⟨hNS,hRange⟩ := hNormal hT hμ.le hSlow w Z X m hVread hSpace hBud hv hm hGeo hvOff
  have hZQ (t : I) : SpatialGevreySup (Z [] t : Space → AcousticFibre) (L*μ) Rn :=
    spatialGevreySup_mono (mul_nonneg hL.le hμ.le) hS₀.le le_rfl (le_max_left _ _) (hBud t).1
  have hNQ (t : I) : SpatialGevreySup (fun x => m (t,x)) Cn Rn :=
    spatialGevreySup_mono hCn hSn.le le_rfl (le_max_right _ _) (hNS t)
  have hVS (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ Metric.closedBall (0:Space) B) : w.v t x = 0 :=
    hvOff t ht x (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx)
  have hAq := hAmp hT hX₀ hμ.le hSlow Z (Function.uncurry w.v) m a
    hVread hSpace hZQ hv hm ha hNQ hRange (isCompact_closedBall _ _) hK hVS haOff ha₀ hMat
  have hAqₜ := hAmpₜ (A := C) (Rₐ := Q*X₀^1000) hT hμ.le hC.le
    (mul_nonneg hQ.le (pow_nonneg (zero_le_two.trans hX₀) _))
    Z (Function.uncurry w.v) m a hVread hSpace hZQ hv hm ha hNQ hRange
    (isCompact_closedBall _ _) hVS hMat hAq
  refine ⟨hRange,fun t => ⟨hNQ t,hAq t,?_⟩⟩
  have hX : 1 ≤ X₀^1000 := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hX₀)
  have hPoly : 1+Q*X₀^1000 ≤ (1+Q)*X₀^1000 := by rw [add_mul,one_mul]; exact add_le_add hX le_rfl
  refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ ?_ (hAqₜ t)
  · calc
      _ ≤ (E*((1+Q)*X₀^1000)*C)*μ^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly hE.le) hC.le) (sq_nonneg μ)
      _ = _ := by dsimp only [Cₜ]; ring
  · exact (mul_le_mul_of_nonneg_left hPoly hJ.le).trans_eq (by dsimp only [Qₜ]; ring)

end ChaplyginBlowup.Seed
