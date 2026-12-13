import ChaplyginBlowup.OpenAIGeometry.Assembly
import ChaplyginBlowup.RayGeometryOutput
import ChaplyginBlowup.TransversePropagatorPhysicalPath

/-! The physical geometry estimate bounds the actual normalized evolution
in the transported frame, with the same scalar profile and activation time. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel EulerPacketMovingFrame

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3600000 in
theorem PhysicalGeometryConclusion.normalized_propagator_bound
    {D : PhysicalGeometryData L} {f₀ f₁ Z Z₁ : ℝ → ℝ}
    (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁) (y : L)
    {T : ℝ} {hT : 0 ≤ T} (hSlab : D.S ⊆ Icc 0 T)
    (F : ℝ → Space ≃L[ℝ] Space) (R : E →ₗᵢ[ℝ] Space)
    {K : ℝ} (hK : 0 < K)
    (hF : ∀ r ∈ D.S, ‖(F r).toContinuousLinearMap‖ ≤ K ∧ ‖(F r).symm.toContinuousLinearMap‖ ≤ K)
    {B : Trace T (E →L[ℝ] E)} (U : Evolution T hT B) :
    let Q (r : ℝ) := (F r).toContinuousLinearMap.comp R.toContinuousLinearMap
    (∀ r ∈ D.S, HasDerivWithinAt Q ((D.M y r).comp (Q r)) D.S r) →
    (∀ r ∈ D.S, D.r y r ≠ 0) →
    (∀ r ∈ D.S, Set.range (Q r) = {u : Space | ⟪D.r y r,u⟫ = 0}) →
    (∀ r (hr : r ∈ D.S) z, B ⟨r,hSlab hr⟩ z = -(2:ℝ) •
      Ring.inverse (gramOperator (Q r)) ((Q r).adjoint (D.M y r (Q r z)))) →
    ∀ s t : Icc (0:ℝ) T, (s:ℝ) ∈ Icc D.t₀ (D.time D.H) → (t:ℝ) ∈ Icc D.t₀ (D.time D.H) → s ≤ t →
    ‖U.propagator t s‖ ≤ (K^2*(560*D.Θ^10/D.ε))*
      (physicalProfile Z D.t₀ D.a D.ε t/physicalProfile Z D.t₀ D.a D.ε s) := by
  intro Q hQ hm hRange hB s t hs ht hst
  let g := physicalProfile Z D.t₀ D.a D.ε
  let C := 560*D.Θ^10/D.ε
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg D.Theta_pos.le _)) D.epsilon_pos.le
  have hForward : Icc D.t₀ (D.time D.H) ⊆ D.S := by
    intro r hr
    have hx := scaledTime_mem D.a_pos D.epsilon_pos hr
    have h := D.time_maps ⟨hx.1,hx.2.trans D.horizon_le_Theta⟩
    change physicalTime D.t₀ D.a D.ε (scaledTime D.t₀ D.a D.ε r) ∈ D.S at h
    rwa [physicalTime_scaledTime D.a_pos.ne' D.epsilon_pos.ne'] at h
  have hStart : D.t₀ ∈ D.S := by
    have h := D.time_maps (show (0:ℝ) ∈ Icc 0 D.Θ from ⟨le_rfl,D.Theta_pos.le⟩)
    simpa only [PhysicalGeometryData.time,physicalTime,mul_zero,add_zero] using h
  have hUnit (r : ℝ) (hr : r ∈ D.S) : IsUnit (gramOperator (Q r)) := by
    apply gramOperator_isUnit (Q r) (inv_pos.mpr hK)
    intro z
    rw [inv_mul_le_iff₀ hK]
    have hz : (F r).symm (Q r z) = R z := (F r).symm_apply_apply (R z)
    rw [← R.norm_map z,← hz]
    exact ((F r).symm.toContinuousLinearMap).le_of_opNorm_le (hF r hr).2 (Q r z)
  apply (U.propagator t s).opNorm_le_bound
    (mul_nonneg (mul_nonneg (sq_nonneg K) hC)
      (div_nonneg (hGeometry.physical_profile_positive _ ht).le (hGeometry.physical_profile_positive _ hs).le))
  intro z
  let w := traceExtension hT (U.propagatorTrace s z)
  let u (r : ℝ) := Q r (w r)
  have hU := transversePropagator_physicalPath (E := E) hSlab Q (D.M y) (D.r y)
    U hQ hm hRange hUnit hB s z
  have hGeomBound := hGeometry.tangent_propagator y u (fun r hr => (hU r hr).2) (hU D.t₀ hStart).1
  have hLabelBound := transverse_label_propagator F R w u g hK.le hC
    (fun r hr => hF r (hForward hr)) hGeometry.physical_profile_positive (fun _ _ => rfl)
    (fun s hs t ht hst => hGeomBound s t hs ht hst)
  have hs₀ : w s = z := by
    change U.propagatorTrace s z (projIcc 0 T hT s) = z
    rw [projIcc_of_mem hT s.property,U.propagatorTrace_apply,U.propagator_self,id_apply]
  have ht₀ : w t = U.propagator t s z := by
    change U.propagatorTrace s z (projIcc 0 T hT t) = _
    rw [projIcc_of_mem hT t.property,U.propagatorTrace_apply]
  have h := hLabelBound s hs t ht hst
  rwa [hs₀,ht₀] at h

end ChaplyginBlowup.Ray
