import ChaplyginBlowup.PhysicalDensity
import ChaplyginBlowup.WeakGradient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The weighted Jacobi projection and the canonical acoustic potential
give the same actual pressure gradient for the same physical force. -/

noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

private theorem mass_potentialPair_to_volume {ρ : Space → ℝ} (hρ : Continuous ρ)
    {k : ℝ≥0} (hk : (volume : Measure Space) ≤ (k:ℝ≥0∞) • massMeasure ρ)
    (p : Potential) (g : Fields (massMeasure ρ)) :
    let μ := massMeasure ρ
    let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ
    (p,g) ∈ homogeneousSpace μ →
    (p,Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hk g) ∈ homogeneousSpace (volume : Measure Space) := by
  intro μ _ h
  let D : Fields μ →L[ℝ] Fields (volume : Measure Space) := Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hk
  let L (z : Potential × Fields μ) : Potential × Fields (volume : Measure Space) := (z.1,D z.2)
  have hL : Continuous L := continuous_fst.prodMk (D.continuous.comp continuous_snd)
  have hClosed : IsClosed (L ⁻¹' (homogeneousSpace (volume : Measure Space) :
      Set (Potential × Fields (volume : Measure Space)))) :=
    ((testValue.prod (testGradient (volume : Measure Space))).range.isClosed_topologicalClosure).preimage hL
  have hMap : ((testValue.prod (testGradient μ)).range : Set (Potential × Fields μ)) ⊆
      L ⁻¹' (homogeneousSpace (volume : Measure Space) : Set (Potential × Fields (volume : Measure Space))) := by
    rintro _ ⟨φ,rfl⟩
    have he : D (testGradient μ φ) = testGradient (volume : Measure Space) φ := by
      apply Lp.ext
      have hc := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hk (testGradient μ φ)
      have hAc : (testGradient μ φ : Space → Space) =ᵐ[volume] gradient φ :=
        (Measure.absolutelyContinuous_of_le_smul hk).ae_le (testGradient_ae μ φ)
      exact hc.trans (hAc.trans (testGradient_ae (volume : Measure Space) φ).symm)
    change (testValue φ,D (testGradient μ φ)) ∈ homogeneousSpace (volume : Measure Space)
    rw [he]
    exact (testValue.prod (testGradient (volume : Measure Space))).range.le_topologicalClosure ⟨φ,rfl⟩
  exact closure_minimal hMap hClosed h

set_option maxHeartbeats 5900000 in
theorem mass_projection_eq_canonical_ae {ρ : Space → ℝ} (hρ : Continuous ρ)
    {a : ℝ} (ha : 0 < a) (hLower : ∀ x, a ≤ ρ x)
    (hSmall : ∀ᵐ x ∂(volume : Measure Space), |relativeDensity ρ x| ≤ 1/2)
    (F : Fields (massMeasure ρ)) (H : VelocityL2)
    (hF : (F : Space → Space) =ᵐ[volume] H)
    (p : Potential) (g : VelocityL2) (hpg : SolvesMassEquation ρ H (p,g)) :
    (projection (massMeasure ρ) F : Space → Space) =ᵐ[volume] g := by
  let μ := massMeasure ρ
  let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  obtain ⟨k,hk⟩ := volume_le_massMeasure ha hLower
  let D : Fields μ →L[ℝ] VelocityL2 := Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hk
  let J := projection μ F
  obtain ⟨r,hr,_⟩ := unique_potential μ k hk (projection_mem F)
  have hV : (r,D J) ∈ homogeneousSpace (volume : Measure Space) := mass_potentialPair_to_volume hρ hk r J hr
  have hJae : (D J : Space → Space) =ᵐ[volume] J := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hk J
  have hEq : SolvesMassEquation ρ H (r,D J) := by
    refine ⟨hV,?_⟩
    intro φ
    have h := weak_divergence hρ F φ.contDiff φ.hasCompactSupport
    change (∫ x, ⟪F x-J x,gradient φ x⟫
      ∂(volume : Measure Space).withDensity (fun x => ENNReal.ofReal (ρ x))) = 0 at h
    rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hF,hJae] with x hx hj
    rw [ENNReal.toReal_ofReal (ha.le.trans (hLower x)),smul_eq_mul,hx,← hj]
  have hUnique := (existsUnique_mass_equation (ha.trans_le (hLower 0)) hρ.aemeasurable hSmall H).unique hEq hpg
  exact hJae.symm.trans (by rw [show D J = g from congrArg Prod.snd hUnique])

end ChaplyginBlowup.Helmholtz
