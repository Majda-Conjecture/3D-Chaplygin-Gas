import ChaplyginBlowup.AcousticPotentialLocal
import ChaplyginBlowup.AcousticSpatialMollifiedSourceLimit

/-! The three physical spacetime fields of the original cutoff solution
are strongly approximated by the actual pure spatial convolution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Dyadic

open Acoustic

/-- The joint L² approximation is independent of changes to the
input representative on a null subset of the original slab. -/
theorem spatiallyMollify_l2_error_zero_of_memLp {τ : Measure ℝ} [SFinite τ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : SpaceTime → E} (hF : MemLp F 2 (τ.prod volume)) :
    Tendsto (fun n => eLpNorm (spatiallyMollify n F-F) 2 (τ.prod volume)) atTop (𝓝 0) := by
  let G := hF.1.mk F
  have hG : MemLp G 2 (τ.prod volume) := (memLp_congr_ae hF.1.ae_eq_mk).mp hF
  have h := spatiallyMollify_l2_error_zero hF.1.stronglyMeasurable_mk hG
  refine h.congr fun n => eLpNorm_congr_ae ?_
  exact Filter.EventuallyEq.symm ((spatiallyMollify_congr_ae n hF.1.ae_eq_mk).sub hF.1.ae_eq_mk)

end ChaplyginBlowup.Dyadic

namespace ChaplyginBlowup.Acoustic

open Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 1800000 in
/-- The joint L² error includes the actual potential divided by radius.
Its convergence follows from the weak gradient of the same spatial
convolution and the original Hardy inequality. -/
theorem Variables.Sobolev.spatiallyMollify_acoustic_l2_errors_zero {τ : Measure ℝ} [SFinite τ]
    {U : Variables ℝ} (hU : U.Sobolev τ) {K : Set Space} (hK : IsCompact K)
    (hSupp : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ K → U.potential (t,x) = 0)
    (hp : MemLp U.p 2 (τ.prod volume)) (hq : MemLp U.q 2 (τ.prod volume)) :
    let μ := τ.prod (volume : Measure Space)
    let V (n : ℕ) := (⟨spatiallyMollify n U.p,spatiallyMollify n U.q,spatiallyMollify n U.potential⟩ : Variables ℝ)
    (∀ n, (V n).Sobolev τ) ∧
    Tendsto (fun n => eLpNorm ((V n).p-U.p) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm ((V n).q-U.q) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm ((V n).radial-U.radial) 2 μ) atTop (𝓝 0) := by
  intro μ V
  have hV (n : ℕ) : (V n).Sobolev τ := hU.spatiallyMollify_compact_potential hK hSupp n
  have hQ : Tendsto (fun n => eLpNorm ((V n).q-U.q) 2 μ) atTop (𝓝 0) :=
    spatiallyMollify_l2_error_zero_of_memLp hq
  refine ⟨hV,spatiallyMollify_l2_error_zero_of_memLp hp,hQ,?_⟩
  have hT : Tendsto (fun n => 2*eLpNorm ((V n).q-U.q) 2 μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).tendsto 0).comp hQ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞))) hT
    (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro n
  have he : (V n).radial-U.radial = ((V n)-U).radial := by
    funext z
    change (V n).potential z/‖z.2‖-U.potential z/‖z.2‖ = ((V n).potential z-U.potential z)/‖z.2‖
    exact (sub_div _ _ _).symm
  rw [he]
  exact ((hV n).sub hU).radial_eLpNorm_le

end ChaplyginBlowup.Acoustic
