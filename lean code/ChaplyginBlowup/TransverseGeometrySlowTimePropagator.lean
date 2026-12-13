import ChaplyginBlowup.TransverseGeometryPropagator
import ChaplyginBlowup.TransverseGeometryActivationWeight
import ChaplyginBlowup.LinearEvolutionTimeScaling

/-! Apply the actual geometric propagator bound to the same normalized
evolution after the exact slow-time pullback and activation normalization. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel EulerPacketMovingFrame

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem transportedFrame_inverseAdjoint
    (F : Space ≃L[ℝ] Space) (R : E →ₗᵢ[ℝ] Space) (m₀ : Space) (hm₀ : m₀ ≠ 0)
    (hR : Set.range R = {z : Space | ⟪m₀,z⟫ = 0}) :
    let Q := F.toContinuousLinearMap.comp R.toContinuousLinearMap
    let m := F.symm.toContinuousLinearMap.adjoint m₀
    m ≠ 0 ∧ Set.range Q = {z : Space | ⟪m,z⟫ = 0} := by
  intro Q m
  have hPair (z : Space) : ⟪m,z⟫ = ⟪m₀,F.symm z⟫ := by
    change ⟪F.symm.toContinuousLinearMap.adjoint m₀,z⟫ = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  refine ⟨?_,?_⟩
  · intro hz
    have he := hPair (F m₀)
    rw [hz,inner_zero_left,F.symm_apply_apply,real_inner_self_eq_norm_sq] at he
    have hZero := he.symm
    rw [pow_eq_zero_iff (by decide),norm_eq_zero] at hZero
    exact hm₀ hZero
  · ext z
    constructor
    · rintro ⟨v,rfl⟩
      change ⟪m,F (R v)⟫ = 0
      rw [hPair,F.symm_apply_apply]
      have hv : R v ∈ Set.range R := ⟨v,rfl⟩
      rw [hR] at hv
      exact hv
    · intro hz
      change ⟪m,z⟫ = 0 at hz
      rw [hPair] at hz
      obtain ⟨v,hv⟩ : F.symm z ∈ Set.range R := hR.symm ▸ hz
      refine ⟨v,?_⟩
      change F (R v) = z
      rw [hv,F.apply_symm_apply]

set_option maxHeartbeats 4600000 in
theorem PhysicalGeometryConclusion.normalized_propagator_bound_of_slowTime
    {D : PhysicalGeometryData L} {f₀ f₁ Z Z₁ : ℝ → ℝ}
    (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁) (y : L)
    {T μ : ℝ} (hT : 0 ≤ T) (hμ : 0 ≤ μ) (hSlab : D.S ⊆ Icc 0 (μ*T))
    (hEnd : μ*T ≤ D.time D.H)
    (F : ℝ → Space ≃L[ℝ] Space) (R : E →ₗᵢ[ℝ] Space) (m₀ : Space) (hm₀ : m₀ ≠ 0)
    (hR : Set.range R = {z : Space | ⟪m₀,z⟫ = 0})
    (hNormal : ∀ r ∈ D.S, D.r y r = (F r).symm.toContinuousLinearMap.adjoint m₀)
    (hFrameRate : ∀ r ∈ D.S, HasDerivWithinAt (fun τ => (F τ).toContinuousLinearMap)
      ((D.M y r).comp (F r).toContinuousLinearMap) D.S r)
    {K : ℝ} (hK : 0 < K)
    (hF : ∀ r ∈ D.S, ‖(F r).toContinuousLinearMap‖ ≤ K ∧ ‖(F r).symm.toContinuousLinearMap‖ ≤ K)
    {B : Trace (μ*T) (E →L[ℝ] E)} (U : Evolution (μ*T) (mul_nonneg hμ hT) B) :
    let Q (r : ℝ) := (F r).toContinuousLinearMap.comp R.toContinuousLinearMap
    (∀ r (hr : r ∈ D.S) z, B ⟨r,hSlab hr⟩ z = -(2:ℝ) •
      Ring.inverse (gramOperator (Q r)) ((Q r).adjoint (D.M y r (Q r z)))) →
    let g := geometryActivationWeight hGeometry hμ hEnd
    ∀ s t : Icc (0:ℝ) T, D.t₀ ≤ μ*s → s ≤ t →
    ‖(U.ofSlowTime hT hμ).propagator t s‖ ≤ (K^2*(560*D.Θ^10/D.ε))*g t/g s := by
  intro Q hB g s t hs hst
  let V := (compL ℝ E Space Space).flip R.toContinuousLinearMap
  have hQ (r : ℝ) (hr : r ∈ D.S) : HasDerivWithinAt Q ((D.M y r).comp (Q r)) D.S r :=
    V.hasFDerivAt.comp_hasDerivWithinAt r (hFrameRate r hr)
  have hm (r : ℝ) (hr : r ∈ D.S) : D.r y r ≠ 0 := by
    rw [hNormal r hr]
    exact (transportedFrame_inverseAdjoint (F r) R m₀ hm₀ hR).1
  have hRange (r : ℝ) (hr : r ∈ D.S) : Set.range (Q r) = {u : Space | ⟪D.r y r,u⟫ = 0} := by
    rw [hNormal r hr]
    exact (transportedFrame_inverseAdjoint (F r) R m₀ hm₀ hR).2
  let sSlow := Evolution.slowTimeIndex hμ s
  let tSlow := Evolution.slowTimeIndex hμ t
  have hstSlow : sSlow ≤ tSlow := by
    change μ*(s:ℝ) ≤ μ*(t:ℝ)
    exact mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ (t:ℝ) from hst) hμ
  have hsSlow : (sSlow:ℝ) ∈ Icc D.t₀ (D.time D.H) := ⟨hs,sSlow.property.2.trans hEnd⟩
  have htSlow : (tSlow:ℝ) ∈ Icc D.t₀ (D.time D.H) := ⟨hs.trans hstSlow,tSlow.property.2.trans hEnd⟩
  have hBound := PhysicalGeometryConclusion.normalized_propagator_bound (E := E)
    hGeometry y hSlab F R hK hF U hQ hm hRange hB sSlow tSlow hsSlow htSlow hstSlow
  have hsG : g s = physicalProfile Z D.t₀ D.a D.ε sSlow :=
    geometryActivationWeight_eq_forward hGeometry hμ hEnd s hs
  have htG : g t = physicalProfile Z D.t₀ D.a D.ε tSlow :=
    geometryActivationWeight_eq_forward hGeometry hμ hEnd t htSlow.1
  rw [Evolution.ofSlowTime_propagator,hsG,htG,mul_div_assoc]
  exact hBound

end ChaplyginBlowup.Ray
