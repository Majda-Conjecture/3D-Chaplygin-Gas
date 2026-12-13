import ChaplyginBlowup.AcousticCanonicalCauchy
import ChaplyginBlowup.AcousticMassForce
import ChaplyginBlowup.AcousticMassFeedbackIdentification
import ChaplyginBlowup.AcousticSoundDensityPath
import ChaplyginBlowup.AcousticSkewCoefficientPath
import ChaplyginBlowup.AcousticDifference

/-! The acoustic drive solver with the actual pressure feedback, zero
initial trace, and both original weak acoustic equations. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

structure AcousticDriveSolution (T : ℝ) (hT : 0 < T) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (f : SpaceTime → ℝ) (J : SpaceTime → Space) where
  state : Variables ℝ
  source : Variables ℝ
  energyTrace : Trace T EnergySpace
  state_sobolev : state.Sobolev (timeMeasure T)
  source_sobolev : source.Sobolev (timeMeasure T)
  state_l2 : MemLp state.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space))
  source_l2 : MemLp source.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space))
  zero_trace : energyTrace (leftEndpoint hT.le) = 0
  trace_rep : ∀ t : Icc 0 T, (fun x => state.kineticPair (t,x)) =ᵐ[volume] energyTrace t
  vector_source : IsMassSource (timeMeasure T) (fun t x => (c (t,x))⁻¹)
    (fun z => J z-velocitySkew v z (state.q z)) source
  scalar_source : source.p =ᵐ[(timeMeasure T).prod (volume : Measure Space)] fun z => (c z^2)⁻¹*f z
  mass_equation : WeakBalanceOn (Ioo 0 T) state.p
    (fun z => vectorFlux (c z) (v z) (state.q z) (state.p z))
    (fun z => source.p z+2*(spatialDivergence v z-materialDerivative v c z/c z)*state.p z)
  potential_equation : WeakBalanceOn (Ioo 0 T) state.potential 0
    (fun z => scalarFlux (c z) (v z) (state.q z) (state.p z)+source.potential z)

set_option maxHeartbeats 13000000 in
theorem exists_acousticDriveSolution {T : ℝ} (hT : 0 < T)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ ∞ (Function.uncurry c) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hVc : ContDiffOn ℝ ∞ (Function.uncurry v) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hMin : ∀ t x, c₀ ≤ c t x)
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
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {f : SpaceTime → ℝ} {J : SpaceTime → Space}
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hJ : MemLp J 2 ((timeMeasure T).prod (volume : Measure Space))) :
    Nonempty (AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) f J) := by
  let τ := timeMeasure T
  let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
  let Ω (t : ℝ) (x : Space) := velocitySkew (Function.uncurry v) (t,x)
  have hρ₀ (t : ℝ) : 0 < ρ t 0 := inv_pos.mpr (hc₀.trans_le (hMin t 0))
  have hρ (t : ℝ) : AEMeasurable (ρ t) volume :=
    (((hc t).continuous.measurable).inv).aemeasurable
  let a (t : ℝ) := densityCoefficient (ρ t) (hρ t) (hSmall t)
  have ha : ContinuousOn a (Icc 0 T) :=
    densityCoefficient_inv_sound_continuousOn (c := c) (T := T) (L := Lc)
      hc₀ C.coe_nonneg hC hMin hρ hSmall hLc
  have hΩ (t : ℝ) : MemLp (Ω t) ⊤ (volume : Measure Space) :=
    acousticSkew_memLp (v := v) (K := Kv) t (hv t) (hKv t)
  let Ω' (t : ℝ) := spatialCoefficientL2 (hΩ t)
  have hΩ' : ContinuousOn Ω' (Icc 0 T) := (acousticSkew_lipschitzOn hΩ hLdv).continuousOn
  let R (t : ℝ) := acousticMassFeedback (a t) (Ω' t)
  have hR : ContinuousOn R (Icc 0 T) := acousticMassFeedback_continuousOn ha hΩ'
  have hRW (t : ℝ) (_ : t ∈ Icc 0 T) (y : EnergySpace) (_ : y ∈ AcousticGradientConstraint) :
      R t y ∈ AcousticGradientConstraint := acousticMassFeedback_mem (a t) (Ω' t) y
  let fs := productL2Slices (μ := τ) (ν := (volume : Measure Space)) (hf.toLp f)
  let Js := productL2Slices (μ := τ) (ν := (volume : Measure Space)) (hJ.toLp J)
  have hfs : ∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[volume] fs t := by
    filter_upwards [productL2Slices_ae (hf.toLp f),Measure.ae_ae_eq_curry_of_prod hf.coeFn_toLp] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx hy
    change fs t x = hf.toLp f (t,x) at hx
    change hf.toLp f (t,x) = f (t,x) at hy
    exact (hx.trans hy).symm
  have hJs : ∀ᵐ t ∂τ, (fun x => J (t,x)) =ᵐ[volume] Js t := by
    filter_upwards [productL2Slices_ae (hJ.toLp J),Measure.ae_ae_eq_curry_of_prod hJ.coeFn_toLp] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx hy
    change Js t x = hJ.toLp J (t,x) at hx
    change hJ.toLp J (t,x) = J (t,x) at hy
    exact (hx.trans hy).symm
  obtain ⟨F,hF,hFm⟩ := exists_acousticMassForce (ρ := ρ) hρ₀ hρ hSmall ha fs Js
  obtain ⟨U,H,E,W,G,hG,hU,hH,hU₂,hH₂,hHp,hHq,hE₀,hER,hUR,hP,hΨ⟩ :=
    exists_originalAcoustic_zeroTrace hT c v hc hv hCc hVc hCm hVm hc₀ hMin hC hV hKc hKv
      hLc hLv hLdc hLdv F hF R hR hRW
  have h := acousticMassFeedback_identification hT (ρ := ρ) hρ₀ hρ hSmall (Ω := Ω) hΩ R hR
    (fun _ => rfl) W F G fs Js (f₀ := f) (c := Function.uncurry c) (J₀ := J)
    hfs hJs hFm hG U H hH hUR hf.1 hCm.aemeasurable hHp hHq
  exact ⟨⟨U,H,E,hU,hH,hU₂,hH₂,hE₀,hER,h.1,h.2,hP,hΨ⟩⟩

set_option maxHeartbeats 6400000 in
def AcousticDriveSolution.sub {T : ℝ} {hT : 0 < T} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹) (hρ : ∀ t, AEMeasurable (fun x => (c (t,x))⁻¹) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    {f g : SpaceTime → ℝ} {J K : SpaceTime → Space}
    (Z : AcousticDriveSolution T hT c v f J) (W : AcousticDriveSolution T hT c v g K) :
    AcousticDriveSolution T hT c v (f-g) (J-K) := by
  let U := Z.state-W.state
  let H := Z.source-W.source
  let E := Z.energyTrace-W.energyTrace
  let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
  have hB := acoustic_balances_sub Z.state W.state Z.source W.source c γ v
    Z.mass_equation W.mass_equation Z.potential_equation W.potential_equation
  refine ⟨U,H,E,Z.state_sobolev.sub W.state_sobolev,Z.source_sobolev.sub W.source_sobolev,
    ?_,?_,?_,acoustic_kineticTrace_sub _ _ _ _ Z.trace_rep W.trace_rep,?_,?_,hB.1,hB.2⟩
  · simpa only [U,Variables.kineticPair_sub] using Z.state_l2.sub W.state_l2
  · simpa only [H,Variables.kineticPair_sub] using Z.source_l2.sub W.source_l2
  · change Z.energyTrace (leftEndpoint hT.le)-W.energyTrace (leftEndpoint hT.le) = 0
    rw [Z.zero_trace,W.zero_trace,sub_self]
  · apply (Z.vector_source.sub hρ₀ hρ hSmall W.vector_source).congr_raw
    exact Eventually.of_forall fun z => by
      change (J z-velocitySkew v z (Z.state.q z))-(K z-velocitySkew v z (W.state.q z)) =
        J z-K z-velocitySkew v z (Z.state.q z-W.state.q z)
      rw [map_sub]
      abel
  · filter_upwards [Z.scalar_source,W.scalar_source] with z hz hw
    change Z.source.p z-W.source.p z = (c z^2)⁻¹*(f z-g z)
    rw [hz,hw,mul_sub]

end ChaplyginBlowup.Acoustic
