import ChaplyginBlowup.AcousticFluxPrimitive
import ChaplyginBlowup.AcousticSourcePotentialPath

/-! Recover the time primitive with the exact physical scalar flux
cσ − v⋅q and the actual gradient-source potential. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 7200000 in
theorem exists_physicalAcousticPotential_flux {T : ℝ} (hT : 0 < T)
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
    ∃ (U : Trace T EnergySpace) (ψ : Trace T Potential) (A : TimeL2 T ScalarL2)
      (B : ℝ → Potential) (G : TimeL2 T EnergySpace),
      U (leftEndpoint hT.le) = x ∧
      G = F + boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le U) ∧
      G ∈ timeSubspace AcousticGradientConstraint T ∧
      S.IsWeakEvolution ⊤ x G (traceToLp hT.le U) ∧
      (∀ t, U t ∈ AcousticGradientConstraint) ∧
      (∀ t, (ψ t,acousticVectorL2 (U t)) ∈ homogeneousSpace (volume : Measure Space)) ∧
      MemLp B 2 (timeMeasure T) ∧
      (∀ᵐ t ∂timeMeasure T, (B t,acousticVectorL2 (G t)) ∈ homogeneousSpace (volume : Measure Space)) ∧
      (∀ᵐ t ∂timeMeasure T, (A t : Space → ℝ) =ᵐ[volume] fun a =>
        c t a * (traceExtension hT.le U t a).fst - ⟪v t a,(traceExtension hT.le U t a).snd⟫) ∧
      ∀ t : Icc (0 : ℝ) T,
        ((ψ t-ψ (leftEndpoint hT.le) : Potential) : Space → ℝ) =ᵐ[volume]
          fun a => (∫ s in 0..(t : ℝ), A s) a + (∫ s in 0..(t : ℝ), B s) a := by
  intro S
  obtain ⟨U,ψ,G,hU₀,hG,hGW,hEq,hU,hψ⟩ :=
    exists_physicalAcousticEnergy hT c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv F hF R hR hRW hx
  obtain ⟨B,hB,hBs⟩ := exists_gradientSource_potentialPath G hGW
  have hm (t : ℝ) :
      MemLp (fun a => acousticPotentialCoefficient (c t a) (v t a)) ∞ (volume : Measure Space) :=
    (acousticPotentialCoefficient_regular (hc t) (hv t) (hC t) (hV t) (hKc t) (hKv t)).1
  let M (t : ℝ) := spatialCoefficientL2 (hm t)
  let Y := traceExtension hT.le U
  let a (t : ℝ) := acousticScalarL2 (M t (Y t))
  have hCauchy : Continuous Y := U.continuous.comp continuous_projIcc
  have hA : ContinuousOn a (Icc 0 T) := acousticScalarL2.continuous.comp_continuousOn
    ((acousticPotentialCoefficient_lipschitzOn hm hLc hLv).continuousOn.clm_apply hCauchy.continuousOn)
  let A := continuousTimeL2 hA
  have hRep : ∀ᵐ t ∂timeMeasure T, (A t : Space → ℝ) =ᵐ[volume]
      fun z => c t z * (Y t z).fst - ⟪v t z,(Y t z).snd⟫ := by
    filter_upwards [continuousTimeL2_ae hA] with t ht
    change A t = a t at ht
    rw [ht]
    filter_upwards [acousticScalarL2_ae (M t (Y t)),spatialCoefficientL2_ae (hm t) (Y t)]
      with z h₁ h₂
    change acousticScalarL2 (M t (Y t)) z = _
    rw [h₁,show M t (Y t) z = _ from h₂,acousticPotentialCoefficient_apply]
    rfl
  refine ⟨U,ψ,A,B,G,hU₀,hG,hGW,hEq,hU,hψ,hB,hBs,hRep,?_⟩
  have hW : S.IsWeakEvolution ⊤ (U (leftEndpoint hT.le)) G (traceToLp hT.le U) := hU₀.symm ▸ hEq
  apply acousticPotential_sub_eq_integrated_flux hT S U ψ hψ G hW A hB hBs
  intro w dw hw
  filter_upwards [continuousTimeL2_ae hA,ae_restrict_mem measurableSet_Ioc] with t hat htime
  have ht := Ioc_subset_Icc_self htime
  have hQ := acousticPhysicalLowerMemLp (hc t) (hv t) (hKc t) (hKv t)
  have hr := acousticPotentialCoefficient_regular (hc t) (hv t) (hC t) (hV t) (hKc t) (hKv t)
  obtain ⟨hreg,D,hD,hb⟩ := hr.2
  have htU : Y t ∈ AcousticGradientConstraint := hU (projIcc 0 T hT.le t)
  rw [show A t = a t from hat]
  exact acousticVectorAdjoint_pair S ht (hc t) (hv t) (fun _ => rfl) hQ rfl
    (hm t) hreg hD hb htU hw

end ChaplyginBlowup.Acoustic
