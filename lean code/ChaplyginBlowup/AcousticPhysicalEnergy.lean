import ChaplyginBlowup.AcousticPhysicalSlab
import ChaplyginBlowup.AcousticGradientGenerator
import ChaplyginBlowup.AcousticContinuousPotential
import ChaplyginBlowup.SymmetricSlabBoundedFeedback
import ChaplyginBlowup.SymmetricWeakUnprojected

/-! Existence for the original symmetric acoustic variables, in true
physical L² and with the continuous homogeneous Sobolev potential. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 5000000 in
theorem exists_physicalAcousticEnergy {T : ℝ} (hT : 0 < T)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (F : TimeL2 T EnergySpace) (hF : F ∈ timeSubspace AcousticGradientConstraint T)
    (R : ℝ → EnergySpace →L[ℝ] EnergySpace) (hR : ContinuousOn R (Icc 0 T))
    (hRW : ∀ t ∈ Icc 0 T, ∀ y ∈ AcousticGradientConstraint, R t y ∈ AcousticGradientConstraint)
    {x : EnergySpace} (hx : x ∈ AcousticGradientConstraint) :
    let S := physicalAcousticSlab c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv
    ∃ (U : Trace T EnergySpace) (ψ : Trace T Potential) (G : TimeL2 T EnergySpace),
      U (leftEndpoint hT.le) = x ∧
      G = F + boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le U) ∧
      G ∈ timeSubspace AcousticGradientConstraint T ∧
      S.IsWeakEvolution ⊤ x G (traceToLp hT.le U) ∧
      (∀ t, U t ∈ AcousticGradientConstraint) ∧
      ∀ t, (ψ t,acousticVectorL2 (U t)) ∈ homogeneousSpace (volume : Measure Space) := by
  intro S
  obtain ⟨C₀,hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  let M := max 0 C₀
  have hM : 0 ≤ M := le_max_left ..
  have hRM (t : ℝ) (ht : t ∈ Icc 0 T) : ‖R t‖ ≤ M :=
    (hC₀ t ht).trans (le_max_right ..)
  let S' := S.withLowerFeedback R hR hM hRM
  obtain ⟨U,h₀,hU,hEq⟩ := exists_symmetricSlabEnergyEvolution hT S' AcousticGradientConstraint
    acousticGradientProjection_translate F hF hx
  let Y := traceToLp hT.le U
  let P := boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) Y
  let G := F+P
  have hG : G ∈ timeSubspace AcousticGradientConstraint T := by
    apply (mem_timeSubspace_iff AcousticGradientConstraint G).2
    filter_upwards [Lp.coeFn_add F P,boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hR) Y,
      traceToLp_ae hT.le U,(mem_timeSubspace_iff AcousticGradientConstraint F).1 hF,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
      with t h₁ h₂ h₃ hF' ht
    change G t = F t+P t at h₁
    rw [h₁,show P t = R t (Y t) from h₂,show Y t = traceExtension hT.le U t from h₃]
    exact AcousticGradientConstraint.add_mem hF'
      (hRW t (Ioc_subset_Icc_self ht) _ (hU (projIcc 0 T hT.le t)))
  have h := SymmetricSlabCoefficients.IsWeakEvolution.feedback_as_source S
    AcousticGradientConstraint R hR hM hRM hEq
  obtain ⟨ψ,hψ⟩ := exists_continuousPotential_of_energyTrace U hU
  refine ⟨U,ψ,G,h₀,rfl,hG,SymmetricSlabCoefficients.IsWeakEvolution.unprojected S
    acousticGradientProjection_translate ?_ hx hG h,hU,hψ⟩
  intro t ht u hu du hdu
  obtain ⟨hm,hA,D,hD,hAD⟩ := acousticPotentialCoefficient_regular (hc t) (hv t)
    (hC t) (hV t) (hKc t) (hKv t)
  have hQ := acousticPhysicalLowerMemLp (hc t) (hv t) (hKc t) (hKv t)
  exact acousticGenerator_mem (hc t) (hv t) (S.principalMemLp t) hQ hm hA hD hAD hu hdu

end ChaplyginBlowup.Acoustic
