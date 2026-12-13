import ChaplyginBlowup.MassWeightedEstimate
import ChaplyginBlowup.MorawetzRemainder

/-! Use the Hardy inequalities to bound the term f/r by the gradient of the homogeneous Sobolev potential f in the ordinary and annular source norms. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open Helmholtz ChaplyginBlowup.Dyadic

variable {ι : Type*} [MeasurableSpace ι]

/-- (π, ∇ψ, ψ) for a solution, or (G, ∇f, f) for a source. -/
structure Variables (ι : Type*) where
  p : ι × Space → ℝ
  q : ι × Space → Space
  potential : ι × Space → ℝ

namespace Variables

def radial (U : Variables ι) (z : ι × Space) : ℝ := U.potential z / ‖z.2‖
def kinetic (U : Variables ι) (z : ι × Space) : ℝ := Real.sqrt ((U.p z)^2+‖U.q z‖^2)
def size (U : Variables ι) (z : ι × Space) : ℝ := localEnergySize (U.p z) (U.potential z) (U.q z) z.2

/-- The potential is the L⁶ representative of a homogeneous Sobolev function.
The time measurability of the abstract L²-valued gradient is a consequence. -/
structure Sobolev (τ : Measure ι) (U : Variables ι) : Prop where
  p_meas : AEStronglyMeasurable U.p (τ.prod volume)
  q_meas : AEStronglyMeasurable U.q (τ.prod volume)
  potential_meas : AEStronglyMeasurable U.potential (τ.prod volume)
  slices : ∀ᵐ t ∂τ, ∃ g : gradientSpace (volume : Measure Space),
    ((fun x => U.q (t,x)) =ᵐ[volume] g.val) ∧ ((fun x => U.potential (t,x)) =ᵐ[volume] potentialOf g)

variable {τ : Measure ι} {U : Variables ι}

theorem Sobolev.radial_meas (h : Sobolev τ U) : AEStronglyMeasurable U.radial (τ.prod volume) :=
  (h.potential_meas.aemeasurable.div (continuous_norm.measurable.comp measurable_snd).aemeasurable).aestronglyMeasurable

theorem Sobolev.kinetic_meas (h : Sobolev τ U) : AEStronglyMeasurable U.kinetic (τ.prod volume) :=
  ((h.p_meas.aemeasurable.pow_const 2).add (h.q_meas.norm.aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable

theorem Sobolev.size_meas (h : Sobolev τ U) : AEStronglyMeasurable U.size (τ.prod volume) :=
  (((h.p_meas.aemeasurable.pow_const 2).add (h.q_meas.norm.aemeasurable.pow_const 2)).add
    (h.radial_meas.aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable

omit [MeasurableSpace ι] in
theorem components_le_size (U : Variables ι) (z : ι × Space) :
    |U.p z| ≤ U.size z ∧ ‖U.q z‖ ≤ U.size z ∧ |U.radial z| ≤ U.size z := by
  change _ ≤ Real.sqrt _ ∧ _ ≤ Real.sqrt _ ∧ _ ≤ Real.sqrt _
  unfold radial
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith [sq_nonneg ‖U.q z‖,sq_nonneg (U.potential z/‖z.2‖)]
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith [sq_nonneg (U.p z),sq_nonneg (U.potential z/‖z.2‖)]
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith [sq_nonneg (U.p z),sq_nonneg ‖U.q z‖]

omit [MeasurableSpace ι] in
theorem q_le_kinetic (U : Variables ι) (z : ι × Space) : ‖U.q z‖ ≤ U.kinetic z :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

omit [MeasurableSpace ι] in
private theorem size_le_sum (U : Variables ι) (z : ι × Space) : ‖U.size z‖ ≤ U.kinetic z + ‖U.radial z‖ := by
  have hk : 0 ≤ U.kinetic z := Real.sqrt_nonneg _
  have hk₂ : (U.kinetic z)^2 = (U.p z)^2 + ‖U.q z‖^2 := Real.sq_sqrt (by positivity)
  rw [Real.norm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg hk (norm_nonneg _),?_⟩
  change (U.p z)^2+‖U.q z‖^2+(U.radial z)^2 ≤ _
  rw [Real.norm_eq_abs]
  nlinarith only [hk₂,sq_abs (U.radial z),mul_nonneg hk (abs_nonneg (U.radial z))]

omit [MeasurableSpace ι] in
theorem size_enorm_square (U : Variables ι) (z : ι × Space) :
    ‖U.size z‖ₑ^2 = ENNReal.ofReal ((U.p z)^2+‖U.q z‖^2+(U.radial z)^2) := by
  rw [Real.enorm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (show 0 ≤ U.size z from Real.sqrt_nonneg _) 2]
  exact congrArg ENNReal.ofReal (Real.sq_sqrt (x := (U.p z)^2+‖U.q z‖^2+(U.radial z)^2) (by positivity))

omit [MeasurableSpace ι] in
private theorem size_norm_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (Z : α → ι × Space)
    (hk : AEStronglyMeasurable (fun a => U.kinetic (Z a)) μ)
    (hr : AEStronglyMeasurable (fun a => U.radial (Z a)) μ) :
    eLpNorm (fun a => U.size (Z a)) 2 μ ≤ eLpNorm (fun a => U.kinetic (Z a)) 2 μ +
      eLpNorm (fun a => U.radial (Z a)) 2 μ := by
  let k := fun a => U.kinetic (Z a)
  let r := fun a => U.radial (Z a)
  calc
    _ ≤ eLpNorm (k + (fun a => ‖r a‖)) 2 μ :=
      eLpNorm_mono_ae_real (Eventually.of_forall (fun a => size_le_sum U (Z a)))
    _ ≤ _ := by simpa only [eLpNorm_norm,k,r] using eLpNorm_add_le hk hr.norm (by norm_num : (1:ℝ≥0∞) ≤ 2)

theorem Sobolev.slice_bound (h : Sobolev τ U) :
    ∀ᵐ t ∂τ, eLpNorm (fun x => U.size (t,x)) 2 volume ≤ 3*eLpNorm (fun x => U.kinetic (t,x)) 2 volume := by
  filter_upwards [h.slices,h.kinetic_meas.prodMk_left,h.radial_meas.prodMk_left] with t ht hk hr
  obtain ⟨g,hq,hφ⟩ := ht
  have he : (fun x => U.radial (t,x)) =ᵐ[volume] fun x => potentialOf g x / ‖x‖ :=
    hφ.mono (fun x hx => congrArg (· / ‖x‖) hx)
  have hqk : eLpNorm (fun x => U.q (t,x)) 2 volume ≤ eLpNorm (fun x => U.kinetic (t,x)) 2 volume :=
    eLpNorm_mono_ae_real (Eventually.of_forall fun x => q_le_kinetic U (t,x))
  have bound := Hardy.homogeneous_hardy (potentialOf_mem g)
  rw [← eLpNorm_congr_ae he,Lp.enorm_def,← eLpNorm_congr_ae hq] at bound
  calc
    _ ≤ _ := size_norm_le volume (fun x => (t,x)) hk hr
    _ ≤ _ := add_le_add_right (bound.trans (mul_le_mul_right hqk 2)) _
    _ = _ := by rw [show (3:ℝ≥0∞)=1+2 by norm_num,add_mul,one_mul]

/-- The measurable L² gradient sections are recovered from the given physical representatives. -/
theorem Sobolev.measurable_sections [SFinite τ] (h : Sobolev τ U) :
    ∃ g : ι → gradientSpace (volume : Measure Space), AEStronglyMeasurable g τ ∧
      ∀ᵐ t ∂τ, ((fun x => U.q (t,x)) =ᵐ[volume] (g t).val) ∧
        ((fun x => U.potential (t,x)) =ᵐ[volume] potentialOf (g t)) := by
  have hs : ∀ᵐ t ∂τ, MemLp (fun x => U.q (t,x)) 2 volume := by
    filter_upwards [h.slices] with t ht
    obtain ⟨g,hq,_⟩ := ht
    exact (memLp_congr_ae hq).mpr (Lp.memLp g.val)
  obtain ⟨H,hH,hrep⟩ := exists_velocity_sections τ h.q_meas hs
  let P := (gradientSpace (volume : Measure Space)).orthogonalProjectionOnto
  refine ⟨fun t => P (H t),P.continuous.comp_aestronglyMeasurable hH.aestronglyMeasurable,?_⟩
  filter_upwards [h.slices,hrep] with t ht he
  obtain ⟨g,hq,hφ⟩ := ht
  have heq : H t = g.val := Lp.ext (he.trans hq)
  rw [heq]
  simpa only [P,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using And.intro hq hφ

/-- The complete Morawetz source size costs at most nine times the physical LE* source size. -/
theorem Sobolev.weighted_bound [SFinite τ] (h : Sobolev τ U) :
    sourceNorm τ U.size ≤ 9 * sourceNorm τ U.kinetic := by
  obtain ⟨g,hg,hrep⟩ := h.measurable_sections
  have hrad : ∀ᵐ t ∂τ, (fun x => U.radial (t,x)) =ᵐ[volume] radialPotential (g t) := by
    filter_upwards [hrep] with t ht
    have he : (fun x => U.radial (t,x)) =ᵐ[volume] fun x => potentialOf (g t) x / ‖x‖ :=
      ht.2.mono fun x hx => congrArg (· / ‖x‖) hx
    exact he.trans (radialPotential_ae _).symm
  have hHardy := Hardy.annular_hardy τ g hg
  rw [fieldSourceNorm_eq_sourceNorm τ _ _ h.radial_meas hrad,
    fieldSourceNorm_eq_sourceNorm τ _ _ h.q_meas (hrep.mono fun _ ht => ht.1)] at hHardy
  have hq : sourceNorm τ U.q ≤ sourceNorm τ U.kinetic := by
    apply ENNReal.tsum_le_tsum
    intro j
    exact mul_le_mul_right (eLpNorm_mono_ae_real (Eventually.of_forall (q_le_kinetic U))) _
  calc
    _ ≤ ∑' j, weight j * (shellL2 τ U.kinetic j + shellL2 τ U.radial j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      exact mul_le_mul_right (size_norm_le ((τ.prod volume).restrict (cylinder j)) id
        h.kinetic_meas.restrict h.radial_meas.restrict) _
    _ = sourceNorm τ U.kinetic + sourceNorm τ U.radial := by simp only [mul_add,ENNReal.tsum_add,sourceNorm]
    _ ≤ _ := add_le_add_right (hHardy.trans (mul_le_mul_right hq 8)) _
    _ = _ := by rw [show (9:ℝ≥0∞)=1+8 by norm_num,add_mul,one_mul]

end Variables

/-- Spatial L² peak over the time measure, which may be restricted to the given interval. -/
def peakNorm {E : Type*} [NormedAddCommGroup E] (τ : Measure ι) (F : ι × Space → E) : ℝ≥0∞ :=
  essSup (fun t => eLpNorm (fun x => F (t,x)) 2 volume) τ

theorem Variables.Sobolev.ordinary_bound {τ : Measure ι} {U : Variables ι} (h : U.Sobolev τ) :
    ordinaryNorm τ U.size ≤ 3 * ordinaryNorm τ U.kinetic := by
  rw [ordinaryNorm,ordinaryNorm,← lintegral_const_mul' _ _ (by norm_num : (3:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono_ae h.slice_bound

theorem Variables.Sobolev.peak_bound {τ : Measure ι} {U : Variables ι} (h : U.Sobolev τ) :
    peakNorm τ U.size ≤ 3 * peakNorm τ U.kinetic := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h.slice_bound,ENNReal.ae_le_essSup (μ := τ) (fun t => eLpNorm (fun x => U.kinetic (t,x)) 2 volume)] with t ht hpeak
  exact ht.trans (mul_le_mul_right hpeak 3)

/-- Timewise Cauchy–Schwarz for an ordinary physical forcing. -/
theorem ordinary_pairing (τ : Measure ι) {U F : ι × Space → ℝ}
    (hU : AEStronglyMeasurable U (τ.prod volume)) (hF : AEStronglyMeasurable F (τ.prod volume)) :
    (∫⁻ z, ‖U z‖ₑ * ‖F z‖ₑ ∂τ.prod volume) ≤ peakNorm τ U * ordinaryNorm τ F := by
  rw [lintegral_prod (fun z => ‖U z‖ₑ*‖F z‖ₑ) (hU.enorm.mul hF.enorm)]
  have h (t : ι) (hu : AEStronglyMeasurable (fun x => U (t,x)) volume)
      (hf : AEStronglyMeasurable (fun x => F (t,x)) volume) :
      (∫⁻ x, ‖U (t,x)‖ₑ * ‖F (t,x)‖ₑ) ≤
        eLpNorm (fun x => U (t,x)) 2 volume * eLpNorm (fun x => F (t,x)) 2 volume := by
    have H := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 2) (q := 2) (r := 1) hu hf
      (fun a b : ℝ => a*b) 1 (Eventually.of_forall fun x => by simp [norm_mul])
    simpa only [eLpNorm_one_eq_lintegral_enorm,enorm_mul,ENNReal.coe_one,one_mul] using H
  calc
    _ ≤ ∫⁻ t, peakNorm τ U * eLpNorm (fun x => F (t,x)) 2 volume ∂τ := by
      apply lintegral_mono_ae
      filter_upwards [hU.prodMk_left,hF.prodMk_left,ENNReal.ae_le_essSup (μ := τ) (fun t => eLpNorm (fun x => U (t,x)) 2 volume)] with t hu hf hpeak
      exact (h t hu hf).trans (mul_le_mul_left hpeak _)
    _ = _ := by
      have hs (t : ι) : eLpNorm (fun x => F (t,x)) 2 volume =
          (∫⁻ x, ‖F (t,x)‖ₑ^2)^((2:ℝ)⁻¹) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        norm_num
      have hm : AEMeasurable (fun t => eLpNorm (fun x => F (t,x)) 2 volume) τ := by
        simp_rw [hs]
        exact ((hF.enorm.pow_const (2:ℕ)).lintegral_prod_right' (ν := volume)).pow_const _
      exact lintegral_const_mul'' _ hm

end ChaplyginBlowup.Acoustic
