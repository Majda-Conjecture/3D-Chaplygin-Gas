import ChaplyginBlowup.ClosedSlabFlowChangeOfVariables
import ChaplyginBlowup.LagrangianChangeOfVariables
import ChaplyginBlowup.L2MeasureComparison

/-! Composition with the actual flow on the joint time-space L² space.
Regrouping the resulting field into time slices preserves measurability. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 10500000 in
theorem exists_slabVolumePullbackL2_of_differentiable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {T : ℝ} {X : SpaceTime → Space}
    (hX : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), DifferentiableAt ℝ X z) (hXm : Measurable X)
    (hBij : ∀ t ∈ Ioo 0 T, Function.Bijective (fun a => X (t,a)))
    {m : ℝ} (hm : 0 < m)
    (hLow : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space),
      m ≤ (Piola.jacobian (fun a => X (z.1,a)) z.2).det) :
    ∃ A : Lp K 2 (slabVolume T) →L[ℝ] Lp K 2 (slabVolume T),
      ‖A‖ ≤ Real.sqrt (m⁻¹) ∧
      ∀ f : Lp K 2 (slabVolume T), (A f : SpaceTime → K) =ᵐ[slabVolume T] f ∘ flowLift X := by
  let J (z : SpaceTime) := (Piola.jacobian (fun a => X (z.1,a)) z.2).det
  let ν := slabVolume T
  let ρ (z : SpaceTime) := (1:ℝ)
  let μ := slabMassMeasure T J
  have hρ : slabMassMeasure T ρ = ν := by
    change ν.withDensity (fun _ => ENNReal.ofReal 1) = ν
    simp only [ENNReal.ofReal_one]
    exact withDensity_one (μ := ν)
  have hJ : lagrangianMass X ρ = J := by
    funext z
    simp only [lagrangianMass,ρ,one_mul,J]
  have hPres := measurePreserving_flowLift_mass_of_differentiable hX hXm hBij
    (fun z hz => hm.le.trans (hLow z hz)) (ρ := ρ) measurable_const (fun _ _ => zero_le_one)
  rw [hρ,hJ] at hPres
  have hPres' : MeasurePreserving (flowLift X) μ ν := hPres
  have hν : ν ≤ ENNReal.ofReal (m⁻¹) • μ := by
    change ν ≤ ENNReal.ofReal (m⁻¹) • ν.withDensity (ENNReal.ofReal ∘ J)
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs => rw [← withDensity_one (μ := ν)]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Space)))]
      with z hz
    change 1 ≤ ENNReal.ofReal (m⁻¹)*ENNReal.ofReal (J z)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hm).2 (by simpa only [mul_one] using hLow z hz))
  obtain ⟨P,hP,hPR⟩ := exists_L2_measureComparison (inv_nonneg.mpr hm.le) hν (E := K)
  let Q : Lp K 2 ν →ₗᵢ[ℝ] Lp K 2 μ := Lp.compMeasurePreservingₗᵢ ℝ (flowLift X) hPres'
  have hQ : ‖Q.toContinuousLinearMap‖ ≤ 1 := by
    apply Q.toContinuousLinearMap.opNorm_le_bound zero_le_one
    intro f
    change ‖Q f‖ ≤ 1*‖f‖
    rw [Q.norm_map,one_mul]
  refine ⟨P.comp Q.toContinuousLinearMap,(opNorm_comp_le _ _).trans
    ((mul_le_mul hP hQ (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)),?_⟩
  intro f
  have hAc : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hν
  exact (hPR (Q f)).trans (hAc.ae_le (Lp.coeFn_compMeasurePreserving f hPres'))

end ChaplyginBlowup.Acoustic
