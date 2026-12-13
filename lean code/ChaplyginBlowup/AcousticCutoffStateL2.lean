import ChaplyginBlowup.AcousticActualFluxSourcesClosedSlab
import ChaplyginBlowup.AcousticPotentialLocal
import ChaplyginBlowup.SobolevCutoffLimit

/-! Supply the compact physical data to the closed-slab commutator
without selecting a new acoustic state. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

local notation "Fibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 1500000 in
/-- The pressure, gradient and Hardy component of the same acoustic
solution give its joint spacetime size in L². -/
theorem Variables.Sobolev.size_memLp {τ : Measure ℝ} [SFinite τ] {U : Variables ℝ}
    (hU : U.Sobolev τ) (hp : MemLp U.p 2 (τ.prod volume)) (hq : MemLp U.q 2 (τ.prod volume)) :
    MemLp U.size 2 (τ.prod volume) := by
  have hr := hU.radial_memLp hq
  have hI := (((memLp_two_iff_integrable_sq_norm hp.1).mp hp).add
    ((memLp_two_iff_integrable_sq_norm hq.1).mp hq)).add ((memLp_two_iff_integrable_sq_norm hr.1).mp hr)
  apply (memLp_two_iff_integrable_sq_norm hU.size_meas).mpr
  apply hI.congr
  exact Eventually.of_forall fun z => by
    rw [Pi.add_apply,Pi.add_apply,Real.norm_eq_abs (U.p z),Real.norm_eq_abs (U.radial z),sq_abs,sq_abs]
    change _ = ‖U.size z‖^2
    rw [Real.norm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _)]
    exact (Real.sq_sqrt (show 0 ≤ (U.p z)^2+‖U.q z‖^2+(U.radial z)^2 by positivity)).symm

set_option maxHeartbeats 2800000 in
/-- The input to the spatial commutator is the iterated L² representation
of the actual spatial cutoff of the original pressure and weak gradient. -/
theorem Variables.Sobolev.exists_spatialCut_kineticPair_l2 {T : ℝ}
    {U : Variables ℝ} (hU : U.Sobolev (timeMeasure T))
    (hp : MemLp U.p 2 ((timeMeasure T).prod volume)) (hq : MemLp U.q 2 ((timeMeasure T).prod volume))
    {R : ℝ} (hR : 0 < R) :
    let τ := timeMeasure T
    let V := U.spatialCut R
    let K := tsupport (outerCutoff R)
    ∃ u : TimeL2 T EnergySpace,
      (∀ᵐ t ∂τ, (u t : Space → Fibre) =ᵐ[volume] fun x => V.kineticPair (t,x)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ K → u t x = 0) := by
  intro τ V K
  let μ := τ.prod (volume : Measure Space)
  let χ := outerCutoff R
  have hχ := outerCutoff_smooth R
  have hM₁ : AEStronglyMeasurable (fun z : SpaceTime => χ z.2) μ :=
    (hχ.continuous.comp continuous_snd).aestronglyMeasurable
  have hM₂ : AEStronglyMeasurable (fun z : SpaceTime => gradient χ z.2) μ :=
    ((smooth_gradient hχ).continuous.comp continuous_snd).aestronglyMeasurable
  have hP : AEStronglyMeasurable V.p μ := hM₁.mul hU.p_meas
  have hQ : AEStronglyMeasurable V.q μ := (hM₁.smul hU.q_meas).add (hU.potential_meas.smul hM₂)
  have hMeas : AEStronglyMeasurable V.kineticPair μ := energyPairMap.continuous.comp_aestronglyMeasurable
    (hP.prodMk hQ)
  obtain ⟨C,hC,hB⟩ := Variables.cutError_bound
  have hSize := hU.size_memLp hp hq
  have hNorm (z : SpaceTime) : ‖V.kineticPair z‖ ≤ ‖(2+C)*U.size z‖ := by
    rw [V.kineticPair_norm,Real.norm_of_nonneg (show 0 ≤ (2+C)*U.size z from
      mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
    obtain ⟨hP₀,hQ₀,_⟩ := U.components_le_size z
    have hP₁ := abs_add_le (V.p z-U.p z) (U.p z)
    have hQ₁ := norm_add_le (V.q z-U.q z) (U.q z)
    rw [_root_.sub_add_cancel (V.p z) (U.p z)] at hP₁
    rw [_root_.sub_add_cancel (V.q z) (U.q z)] at hQ₁
    have hcut : |V.p z-U.p z|+‖V.q z-U.q z‖ ≤ C*U.size z := by
      change U.cutError R z ≤ C*U.size z
      exact (Real.norm_of_nonneg (show 0 ≤ U.cutError R z from
        add_nonneg (abs_nonneg _) (norm_nonneg _))) ▸ hB U R hR z
    linarith only [hP₀,hQ₀,hP₁,hQ₁,hcut,V.kinetic_le_components z]
  have hLp : MemLp V.kineticPair 2 μ :=
    (hSize.const_mul (2+C)).mono hMeas (Eventually.of_forall hNorm)
  let L := hLp.toLp V.kineticPair
  let u : TimeL2 T EnergySpace := productL2Slices L
  have hRep : ∀ᵐ t ∂τ, (u t : Space → Fibre) =ᵐ[volume] fun x => V.kineticPair (t,x) := by
    filter_upwards [productL2Slices_ae L,
      Measure.ae_ae_eq_curry_of_prod hLp.coeFn_toLp] with t h₁ h₂
    exact Filter.EventuallyEq.trans h₁ h₂
  refine ⟨u,hRep,?_⟩
  filter_upwards [hRep] with t ht
  filter_upwards [ht] with x hx hxK
  have h₀ : χ x = 0 := image_eq_zero_of_notMem_tsupport hxK
  have h₁ : gradient χ x = 0 := by rw [gradient,fderiv_of_notMem_tsupport ℝ hxK,map_zero]
  rw [hx]
  change energyPairMap (χ x*U.p (t,x),χ x • U.q (t,x)+U.potential (t,x) • gradient χ x) = 0
  simp only [h₀,h₁,zero_mul,zero_smul,smul_zero,add_zero]
  exact energyPairMap.map_zero

end ChaplyginBlowup.Acoustic
