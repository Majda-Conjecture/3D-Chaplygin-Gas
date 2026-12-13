import ChaplyginBlowup.AcousticSpatialCutCoefficient
import ChaplyginBlowup.AcousticSpatialFluxPair

/-! The spatial-only commutator estimate for the actual two acoustic
fluxes, after a spatial cutoff of their coefficient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Fibre" => WithLp 2 (ℝ × Space)
local notation "L²" => HilbertSpatialL2 Fibre

set_option maxHeartbeats 2500000 in
/-- The coefficient of the scalar and vector fluxes is multiplied by the
same compact cutoff. On the region where the cutoff equals one it is the
original coefficient, acting on the same pressure and gradient pair. -/
theorem acousticCutFluxPair_derivative_timeL2_zero {T : ℝ} (hT : 0 ≤ T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ 1 c) (hn : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hK : HasCompactSupport χ)
    (e : Space) (u : TimeL2 T L²) :
    let A (z : SpaceTime) := χ z.2 • acousticFluxPairMap (c z) (v z)
    ∃ M Me : ℝ → L² →L[ℝ] L²,
      (∀ t ∈ Icc 0 T, ∀ w : L², ∀ᵐ x ∂volume, M t w x = A (t,x) (w x)) ∧
      (∀ t ∈ Icc 0 T, ∀ w : L², ∀ᵐ x ∂volume,
        Me t w x = (fderiv ℝ (fun y => A (t,y)) x e) (w x)) ∧
      let J (n : ℕ) := spatialMollifier (K := Fibre) n
      let Jd (n : ℕ) := spatialMollifierDerivative (K := Fibre) n e
      let W (n : ℕ) (t : ℝ) := (Jd n).comp (M t) - (M t).comp (Jd n) - (Me t).comp (J n)
      ∃ hW : ∀ n, MemLp (W n) ∞ (timeMeasure T),
        (∀ n, ∀ᵐ t ∂timeMeasure T,
          IsSpatialWeakDerivative e (J n (M t (u t)) - M t (J n (u t)))
            (boundedL2Multiplier (hW n) u t)) ∧
        Tendsto (fun n => boundedL2Multiplier (hW n) u) atTop (𝓝 0) := by
  intro A
  have hA : ContDiff ℝ 1 A :=
    (hχ.comp contDiff_snd).smul (acousticFluxPairMap_contDiff hc hn hv)
  have hAs (t : ℝ) : ContDiff ℝ 1 (fun x => A (t,x)) :=
    hA.comp (contDiff_const.prodMk contDiff_id)
  have hD (z : SpaceTime) : fderiv ℝ (fun x => A (z.1,x)) z.2 =
      (fderiv ℝ A z).comp (inr ℝ ℝ Space) := by
    obtain ⟨t,x⟩ := z
    have hF : HasFDerivAt A (fderiv ℝ A (t,x)) (t,x) :=
      (hA.differentiable (by simp) (t,x)).hasFDerivAt
    exact (hF.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv
  have hDc : Continuous (fun z : SpaceTime => fderiv ℝ (fun x => A (z.1,x)) z.2) := by
    simp_rw [hD]
    exact (hA.continuous_fderiv (by simp)).clm_comp continuous_const
  exact spatialMollificationError_derivative_timeL2_zero_of_compactCoefficient
    hT hK.isCompact A hA.continuous.continuousOn (fun t _ => hAs t) hDc.continuousOn
    (fun t _ x hx => by
      change χ x • acousticFluxPairMap (c (t,x)) (v (t,x)) = 0
      rw [image_eq_zero_of_notMem_tsupport hx]
      exact zero_smul ℝ (acousticFluxPairMap (c (t,x)) (v (t,x)))) e u

end ChaplyginBlowup.Acoustic
