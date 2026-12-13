import ChaplyginBlowup.LagrangianWeakPiola
import ChaplyginBlowup.L2MeasureComparison
import ChaplyginBlowup.SpatialWeakDerivative

/-! The actual particle-label pullback is bounded on spatial L² when
the Jacobian has its physical positive lower bound. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

open Acoustic Helmholtz

set_option maxHeartbeats 3800000 in
theorem exists_spatialPullbackL2 {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (X : Space ≃ₜ Space) (hX : ContDiff ℝ ∞ (X : Space → Space))
    {m : ℝ} (hm : 0 < m) (hJ : ∀ x, m ≤ (fderiv ℝ (X : Space → Space) x).det) :
    ∃ A : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K,
      ‖A‖ ≤ Real.sqrt m⁻¹ ∧
      ∀ u : HilbertSpatialL2 K, (A u : Space → K) =ᵐ[volume] (u : Space → K) ∘ X := by
  let j (x : Space) := (fderiv ℝ (X : Space → Space) x).det
  let μ := massMeasure j
  have hMassOne : massMeasure (fun _ => (1:ℝ)) = (volume : Measure Space) := by
    change (volume : Measure Space).withDensity (fun _ => ENNReal.ofReal 1) = _
    simp only [ENNReal.ofReal_one]
    exact withDensity_one (μ := (volume : Measure Space))
  have hPres : MeasurePreserving (X : Space → Space) μ volume := by
    have h := measurePreserving_spatial_mass hX (ρ := fun _ => 1) measurable_const
      (fun _ => zero_le_one) (fun x => hm.le.trans (hJ x))
    simpa only [one_mul,hMassOne,μ,j] using h
  have hν : (volume : Measure Space) ≤ ENNReal.ofReal (m⁻¹) • μ := by
    dsimp only [μ]
    rw [massMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs => rw [← withDensity_one (μ := (volume : Measure Space))]
    apply withDensity_mono
    filter_upwards with x
    change 1 ≤ ENNReal.ofReal (m⁻¹)*ENNReal.ofReal (j x)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hm).2 (by simpa only [mul_one] using hJ x))
  obtain ⟨P,hP,hRep⟩ := exists_L2_measureComparison (inv_nonneg.mpr hm.le) hν (E := K)
  let Q : HilbertSpatialL2 K →ₗᵢ[ℝ] Lp K 2 μ := Lp.compMeasurePreservingₗᵢ ℝ X hPres
  let A := P.comp Q.toContinuousLinearMap
  have hQ : ‖Q.toContinuousLinearMap‖ ≤ 1 := by
    apply Q.toContinuousLinearMap.opNorm_le_bound zero_le_one
    intro u
    change ‖Q u‖ ≤ 1*‖u‖
    rw [Q.norm_map,one_mul]
  refine ⟨A,(opNorm_comp_le _ _).trans ((mul_le_mul hP hQ (norm_nonneg _) (by positivity)).trans_eq
    (mul_one _)),?_⟩
  intro u
  have hAc : (volume : Measure Space) ≪ μ := Measure.absolutelyContinuous_of_le_smul hν
  exact (hRep (Q u)).trans (hAc.ae_le (Lp.coeFn_compMeasurePreserving u hPres))

end ChaplyginBlowup
