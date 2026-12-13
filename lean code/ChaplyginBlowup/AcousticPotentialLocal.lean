import ChaplyginBlowup.AcousticSources
import ChaplyginBlowup.TimeSobolevSpace

/-! On the physical slab the actual homogeneous Sobolev potential is
locally integrable, by the spatial Hardy estimate and the joint L² bound. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz

private theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : α → E) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ := by
  simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num))

set_option maxHeartbeats 4700000 in
/-- The original Hardy constant holds for the physical radial component
in the joint time-space L² norm of a canonical Sobolev field. -/
theorem Variables.Sobolev.radial_eLpNorm_le {τ : Measure ℝ} [SFinite τ] {U : Variables ℝ}
    (h : U.Sobolev τ) : eLpNorm U.radial 2 (τ.prod volume) ≤ 2*eLpNorm U.q 2 (τ.prod volume) := by
  have hSq : eLpNorm U.radial 2 (τ.prod volume)^2 ≤ 4*eLpNorm U.q 2 (τ.prod volume)^2 := by
    rw [eLpNorm_two_sq U.radial,eLpNorm_two_sq U.q,
      lintegral_prod _ (h.radial_meas.enorm.pow_const 2),lintegral_prod _ (h.q_meas.enorm.pow_const 2),
      ← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ⊤)]
    apply lintegral_mono_ae
    filter_upwards [h.slices] with t ht
    obtain ⟨g,hg,hφ⟩ := ht
    have hRep : (fun x => U.radial (t,x)) =ᵐ[volume] fun x => potentialOf g x/‖x‖ :=
      hφ.mono fun x hx => congrArg (· / ‖x‖) hx
    have hR := Hardy.homogeneous_hardy (potentialOf_mem g)
    rw [← eLpNorm_congr_ae hRep,Lp.enorm_def,← eLpNorm_congr_ae hg] at hR
    rw [← eLpNorm_two_sq (fun x => U.radial (t,x)),← eLpNorm_two_sq (fun x => U.q (t,x))]
    calc
      _ ≤ (2*eLpNorm (fun x => U.q (t,x)) 2 volume)^2 := pow_le_pow_left' hR 2
      _ = _ := by rw [mul_pow]; norm_num
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp
  simpa only [mul_pow,show (2:ℝ≥0∞)^2 = 4 by norm_num] using hSq

theorem Variables.Sobolev.radial_memLp {τ : Measure ℝ} [SFinite τ] {U : Variables ℝ}
    (h : U.Sobolev τ) (hQ : MemLp U.q 2 (τ.prod volume)) :
    MemLp U.radial 2 (τ.prod volume) :=
  ⟨h.radial_meas,h.radial_eLpNorm_le.trans_lt (ENNReal.mul_lt_top (by norm_num) hQ.2)⟩

theorem Variables.Sobolev.potential_locallyIntegrable {τ : Measure ℝ} [SFinite τ]
    [IsLocallyFiniteMeasure τ] {U : Variables ℝ} (h : U.Sobolev τ)
    (hQ : MemLp U.q 2 (τ.prod volume)) :
    LocallyIntegrable U.potential (τ.prod volume) := by
  apply (((h.radial_memLp hQ).locallyIntegrable (by norm_num)).mul_continuous
    (g := fun z : ℝ × Space => ‖z.2‖) continuous_snd.norm).congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))] with z hz
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)

end ChaplyginBlowup.Acoustic
