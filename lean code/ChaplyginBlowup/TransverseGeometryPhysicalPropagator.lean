import ChaplyginBlowup.TransverseGeometrySlowTimePropagator
import ChaplyginBlowup.LinearEvolutionPropagatorUniqueness
import ChaplyginBlowup.LinearEvolutionOfContinuousGenerator

/-! Compare the actual physical evolution with the slow-time geometric
calculation through their identical physical generator. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel EulerPacketMovingFrame

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9500000 in
theorem PhysicalGeometryConclusion.normalized_propagator_bound_of_physicalGenerator
    {D : PhysicalGeometryData L} {f₀ f₁ Z Z₁ : ℝ → ℝ}
    (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁) (y : L)
    {T μ : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ)
    (hSlab : D.S ⊆ Icc 0 (μ*T)) (hEnd : μ*T ≤ D.time D.H)
    (F : ℝ → Space ≃L[ℝ] Space) (R : E →ₗᵢ[ℝ] Space) (m₀ : Space) (hm₀ : m₀ ≠ 0)
    (hR : Set.range R = {z : Space | ⟪m₀,z⟫ = 0})
    (hNormal : ∀ r ∈ D.S, D.r y r = (F r).symm.toContinuousLinearMap.adjoint m₀)
    (hFrameRate : ∀ r ∈ D.S, HasDerivWithinAt (fun τ => (F τ).toContinuousLinearMap)
      ((D.M y r).comp (F r).toContinuousLinearMap) D.S r)
    {K : ℝ} (hK : 0 < K)
    (hF : ∀ r ∈ D.S, ‖(F r).toContinuousLinearMap‖ ≤ K ∧ ‖(F r).symm.toContinuousLinearMap‖ ≤ K)
    {A : Trace T (E →L[ℝ] E)} (U : Evolution T hT A) :
    let Q (r : ℝ) := (F r).toContinuousLinearMap.comp R.toContinuousLinearMap
    (∀ t : Icc (0:ℝ) T, μ*(t:ℝ) ∈ D.S → ∀ z,
      A t z = -(2*μ) • Ring.inverse (gramOperator (Q (μ*t)))
        ((Q (μ*t)).adjoint (D.M y (μ*t) (Q (μ*t) z)))) →
    let q := geometryActivationWeight hGeometry hμ.le hEnd
    ∀ s t : Icc (0:ℝ) T, D.t₀ ≤ μ*s → s ≤ t →
      ‖U.propagator t s‖ ≤ (K^2*(560*D.Θ^10/D.ε))*q t/q s := by
  intro Q hCoeff q s t hs hst
  let phys (r : Icc (0:ℝ) (μ*T)) : Icc (0:ℝ) T :=
    ⟨(r:ℝ)/μ, div_nonneg r.property.1 hμ.le,
      (div_le_iff₀ hμ).mpr (by simpa only [mul_comm] using r.property.2)⟩
  have hPhys : Continuous phys := (continuous_subtype_val.div_const μ).subtype_mk _
  let B : Trace (μ*T) (E →L[ℝ] E) :=
    ⟨fun r => μ⁻¹ • A (phys r), (A.continuous.comp hPhys).const_smul μ⁻¹⟩
  have hμphys (r : Icc (0:ℝ) (μ*T)) : μ*(phys r:ℝ) = r := by
    change μ*((r:ℝ)/μ) = r
    field_simp [hμ.ne']
  have hB (r : ℝ) (hr : r ∈ D.S) (z : E) : B ⟨r,hSlab hr⟩ z =
      -(2:ℝ) • Ring.inverse (gramOperator (Q r)) ((Q r).adjoint (D.M y r (Q r z))) := by
    let v : Icc (0:ℝ) (μ*T) := ⟨r,hSlab hr⟩
    have hAlign : μ*(phys v:ℝ) = r := hμphys v
    have ht : μ*(phys v:ℝ) ∈ D.S := hAlign.symm ▸ hr
    change μ⁻¹ • A (phys v) z = _
    rw [hCoeff (phys v) ht z,hAlign,smul_smul]
    congr 1
    field_simp [hμ.ne']
  have hSame : A = Evolution.slowTimeCoefficient hμ.le B := by
    apply ContinuousMap.ext
    intro r
    let v := Evolution.slowTimeIndex hμ.le r
    have he : phys v = r := by
      apply Subtype.ext
      change (μ*(r:ℝ))/μ = r
      field_simp [hμ.ne']
    change A r = μ • (μ⁻¹ • A (phys v))
    rw [he,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  obtain ⟨U₀,_⟩ := Evolution.exists_of_continuousGenerator (mul_nonneg hμ.le hT) B
  have hBound := PhysicalGeometryConclusion.normalized_propagator_bound_of_slowTime hGeometry y hT hμ.le hSlab hEnd F R m₀ hm₀ hR
    hNormal hFrameRate hK hF U₀ hB s t hs hst
  rw [Evolution.propagator_eq_of_generator_eq U (U₀.ofSlowTime hT hμ.le) hSame s t]
  exact hBound

end ChaplyginBlowup.Ray
