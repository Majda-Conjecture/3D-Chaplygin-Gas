import ChaplyginBlowup.OriginalWeightedSourceMembership
import ChaplyginBlowup.ConjugatingWeightReciprocalDerivatives

/-! Read the physical weak solution and the original exterior force from
their weighted slab representatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1800000 in
theorem weightedInverseWeakFields_memLp
    {T a R C : ℝ} (ha : 0 ≤ a)
    (c f : SpaceTime → ℝ) (F : SpaceTime → Space) (W : SlabEnergy T)
    (hc : Measurable c)
    (hcHi : ∀ᵐ z ∂slabVolume T, ‖c z‖ ≤ C)
    (hf : MemLp (fun z => conjugatingWeight a R z.2*f z) 2 (slabVolume T))
    (hF : MemLp (fun z => conjugatingWeight a R z.2 • F z) 2 (slabVolume T)) :
    let p (z : SpaceTime) := (conjugatingWeight a R z.2)⁻¹*(W z).fst
    let w (z : SpaceTime) := (conjugatingWeight a R z.2)⁻¹ • (W z).snd
    MemLp p 2 (slabVolume T) ∧ MemLp w 2 (slabVolume T) ∧
    MemLp (fun z => c z^3*p z) 2 (slabVolume T) ∧
    MemLp f 2 (slabVolume T) ∧ MemLp F 2 (slabVolume T) := by
  intro p w
  let χ (z : SpaceTime) := conjugatingWeight a R z.2
  have hχm : Measurable (fun z : SpaceTime => (χ z)⁻¹) :=
    ((conjugatingWeight_contDiff a R).continuous.comp continuous_snd).measurable.inv
  have hχb : ∀ᵐ z : SpaceTime ∂slabVolume T, ‖(χ z)⁻¹‖ ≤ (1:ℝ) :=
    Eventually.of_forall fun z => norm_conjugatingWeight_reciprocal_le_one ha R z.2
  have hχ : MemLp (fun z => (χ z)⁻¹) ⊤ (slabVolume T) :=
    memLp_top_of_bound hχm.aestronglyMeasurable 1 hχb
  have hC : MemLp (fun z => c z^3) ⊤ (slabVolume T) := by
    have hCmeas : Measurable (fun z => c z^3) := hc.pow_const 3
    apply memLp_top_of_bound hCmeas.aestronglyMeasurable (C^3)
    filter_upwards [hcHi] with z hz
    simpa only [Real.norm_eq_abs,abs_pow] using
      pow_le_pow_left₀ (norm_nonneg (c z)) hz 3
  have hW : MemLp (W : SpaceTime → AcousticFibre) 2 (slabVolume T) := by
    rw [slabVolume_eq_prod]
    exact Lp.memLp W
  have h₁ : MemLp (fun z => (W z).fst) 2 (slabVolume T) :=
    (WithLp.fstL 2 ℝ ℝ Space).comp_memLp' hW
  have h₂ : MemLp (fun z => (W z).snd) 2 (slabVolume T) :=
    (WithLp.sndL 2 ℝ ℝ Space).comp_memLp' hW
  have hp : MemLp p 2 (slabVolume T) := h₁.mul' (p := ⊤) (q := 2) (r := 2) hχ
  have hw : MemLp w 2 (slabVolume T) := h₂.smul (p := ⊤) (q := 2) (r := 2) hχ
  refine ⟨hp,hw,hp.mul' (p := ⊤) (q := 2) (r := 2) hC,?_,?_⟩
  · have he : (fun z : SpaceTime => (χ z)⁻¹*(χ z*f z)) =ᵐ[slabVolume T] f :=
      Eventually.of_forall fun z => by
        change (χ z)⁻¹*(χ z*f z) = f z
        rw [← mul_assoc,inv_mul_cancel₀ (conjugatingWeight_pos a R z.2).ne',one_mul]
    exact (memLp_congr_ae he).mp (hf.mul' (p := ⊤) (q := 2) (r := 2) hχ)
  · have he : (fun z : SpaceTime => (χ z)⁻¹ • (χ z • F z)) =ᵐ[slabVolume T] F :=
      Eventually.of_forall fun z => by
        change (χ z)⁻¹ • (χ z • F z) = F z
        rw [smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R z.2).ne',one_smul]
    exact (memLp_congr_ae he).mp (hF.smul (p := ⊤) (q := 2) (r := 2) hχ)

end ChaplyginBlowup.Acoustic
