import ChaplyginBlowup.TransverseHistoryFlowDifferential
import ChaplyginBlowup.RayFlowJacobiStructure

/-! The perpendicular frame is fixed at the initial phase normal and
transported by the actual Chaplygin particle flow. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology
namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

private def fixedTransverseBasis (m₀ : Space) (hm₀ : m₀ ≠ 0) :
    OrthonormalBasis (Fin 2) ℝ (ℝ ∙ m₀)ᗮ := by
  letI : Fact (Module.finrank ℝ Space = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact OrthonormalBasis.fromOrthogonalSpanSingleton 2 hm₀

/-- The same isometric coordinate frame is used along every ray with
the fixed starting normal. -/
def fixedTransverseFrame (m₀ : Space) (hm₀ : m₀ ≠ 0) : P₂ →ₗᵢ[ℝ] Space :=
  ((ℝ ∙ m₀)ᗮ).subtypeₗᵢ.comp (fixedTransverseBasis m₀ hm₀).repr.symm.toLinearIsometry

theorem range_fixedTransverseFrame (m₀ : Space) (hm₀ : m₀ ≠ 0) :
    Set.range (fixedTransverseFrame m₀ hm₀) = {x : Space | ⟪m₀,x⟫ = 0} := by
  let b := fixedTransverseBasis m₀ hm₀
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm z).property
  · intro hx
    let y : (ℝ ∙ m₀)ᗮ := ⟨x,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx⟩
    refine ⟨b.repr y,?_⟩
    change ((b.repr.symm (b.repr y) : (ℝ ∙ m₀)ᗮ) : Space) = x
    rw [LinearIsometryEquiv.symm_apply_apply]

set_option maxHeartbeats 13000000 in
theorem exists_transverseHistoryAmplitude_of_exactParticleFlow
    {T K Kf L : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-K*(T/Real.pi)^2)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρ₀ : ∀ z ∈ U, ρ z ≠ 0) (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (y m₀ : Space) (hm₀ : m₀ ≠ 0) (hSlab : ∀ t ∈ Icc 0 T, (t,y) ∈ O)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hF : ∀ t, (t,y) ∈ O → (F t).toContinuousLinearMap = velocityJacobian X (t,y))
    (hInv : ∀ t ∈ Icc 0 T, ‖(F t).symm.toContinuousLinearMap‖ ≤ Kf)
    (f : Trace T Space) (w₀ : P₂) :
    let A (t : ℝ) := velocityJacobian v (flowLift X (t,y))
    let H (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,y))
    let m (t : ℝ) := (F t).symm.toContinuousLinearMap.adjoint m₀
    (∀ t ∈ Icc 0 T, ‖A t‖ ≤ L) →
    (∀ t ∈ Icc 0 T, ∀ z : Space, ⟪H t z,z⟫ ≤ K*‖z‖^2) →
    (∀ t : Icc (0:ℝ) T, ⟪m t,f t⟫ = 0) →
    ∃ W : Trace T P₂, totalTimeIntegral hT.le (traceToLp hT.le W) = T • w₀ ∧
      let k (t : ℝ) := F t (fixedTransverseFrame m₀ hm₀ (traceExtension hT.le W t))
      ∀ t : Icc (0:ℝ) T, ⟪m t,k t⟫ = 0 ∧
        HasDerivWithinAt k (amplitudeRhs (A t) (m t) (k t)+f t) (Icc 0 T) t := by
  intro A H m hAmax hHmax hf
  let p (t : ℝ) := (t,y)
  have hp : Continuous p := continuous_id.prodMk continuous_const
  have hSlab' : MapsTo p (Icc 0 T) O := hSlab
  have hNear (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᶠ s in 𝓝 t, p s ∈ O :=
    hp.continuousAt.eventually_mem (hO.mem_nhds (hSlab t ht))
  have hF₁ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun s => (F s).toContinuousLinearMap)
      ((A t).comp (F t).toContinuousLinearMap) t := by
    have hJ := ((velocityJacobian_contDiffOn hO hX).contDiffAt
      (hO.mem_nhds (hSlab t ht))).differentiableAt (by simp)
    have h := hasDerivAt_timeSlice (z := (t,y)) hJ
    change HasDerivAt (fun s => velocityJacobian X (s,y))
      (directional (1,0) (velocityJacobian X) (t,y)) t at h
    rw [flowJacobian_time hO hU hX hv hMap hFlow (hSlab t ht),← hF t (hSlab t ht)] at h
    exact h.congr_of_eventuallyEq ((hNear t ht).mono fun s hs => hF s hs)
  have hF₂ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun s => (A s).comp (F s).toContinuousLinearMap)
      (-((H t).comp (F t).toContinuousLinearMap)) t := by
    have h := flowJacobian_time_second_hasDerivAt hO hU hX hv hρ hρ₀ hMap hFlow hMom (hSlab t ht)
    rw [← hF t (hSlab t ht)] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hNear t ht] with s hs
    rw [hF s hs,flowJacobian_time hO hU hX hv hMap hFlow hs]
  have hLift : ContinuousOn (flowLift X) O := continuous_fst.continuousOn.prodMk hX.continuousOn
  have hPath : ContinuousOn (flowLift X ∘ p) (Icc 0 T) := hLift.comp hp.continuousOn hSlab'
  have hMap' : MapsTo (flowLift X ∘ p) (Icc 0 T) U := hMap.comp hSlab'
  have hA : ContinuousOn A (Icc 0 T) :=
    (velocityJacobian_contDiffOn hU hv).continuousOn.comp hPath hMap'
  have hh : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) U :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hH : ContinuousOn H (Icc 0 T) :=
    (velocityJacobian_contDiffOn hU (spatialGradient_contDiffOn hU hh)).continuousOn.comp hPath hMap'
  exact exists_transverseHistoryAmplitude_of_flowDifferential hT hK hKf hL hGap F A H
    (fixedTransverseFrame m₀ hm₀) m₀ hm₀ (range_fixedTransverseFrame m₀ hm₀)
    hF₁ hF₂ hA hH hAmax hHmax hInv f w₀ hf

end ChaplyginBlowup.Ray
