import ChaplyginBlowup.AcousticProjectedSourcePair
import ChaplyginBlowup.AcousticRadialFeedback
import ChaplyginBlowup.AcousticOrdinaryFeedbackSource
import ChaplyginBlowup.AcousticMassSourceAlgebra

/-! The actual zero-trace feedback estimate. First use square-integrability
to establish a finite left side, then absorb the radial feedback. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Dyadic Helmholtz

private def zeroSource : Variables ℝ := ⟨0,0,0⟩

private theorem zeroSource_sobolev (τ : Measure ℝ) : zeroSource.Sobolev τ := by
  refine ⟨aestronglyMeasurable_const,aestronglyMeasurable_const,aestronglyMeasurable_const,?_⟩
  have hz : potentialOf (0 : gradientSpace (volume : Measure Space)) = 0 := by
    simpa only [sub_self] using potentialOf_sub (0 : gradientSpace (volume : Measure Space)) 0
  filter_upwards with t
  refine ⟨0,?_,?_⟩
  · exact (Lp.coeFn_zero Space 2 (volume : Measure Space)).symm
  · rw [hz]
    exact (Lp.coeFn_zero ℝ 6 (volume : Measure Space)).symm

private theorem zeroSource_cost (τ : Measure ℝ) : sourceNorm τ zeroSource.kinetic = 0 := by
  have h : zeroSource.kinetic = 0 := by
    funext z
    simp [zeroSource,Variables.kinetic]
  rw [h]
  simp [sourceNorm,shellL2]

set_option maxHeartbeats 6800000 in
theorem acoustic_feedbackEnergy_bound {T : ℝ}
    {ρ : ℝ → Space → ℝ} (hρ₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hSmall : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (U H : Variables ℝ) (hH : H.Sobolev (timeMeasure T))
    (hU₂ : MemLp U.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hH₂ : MemLp H.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space)))
    {Ω : SpaceTime → Space →L[ℝ] Space} {γ f : SpaceTime → ℝ}
    (hf : AEStronglyMeasurable f ((timeMeasure T).prod (volume : Measure Space)))
    (hγ : MemLp γ ⊤ ((timeMeasure T).prod (volume : Measure Space)))
    {F J : SpaceTime → Space}
    (hF : MemLp F 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hJ : MemLp J 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hP : MemLp (fun z => -(Ω z (U.q z))) 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hMass : IsMassSource (timeMeasure T) ρ (fun z => F z + (J z-Ω z (U.q z))) H)
    (hS : H.p =ᵐ[(timeMeasure T).prod (volume : Measure Space)] f)
    {B : ℝ → ℝ} (hB : ∀ r ∈ Ioi 0, 0 ≤ B r) (hMono : AntitoneOn B (Ioi 0))
    (hCoeff : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), 0 < ‖z.2‖ →
      ‖Ω z‖ ≤ B ‖z.2‖ ∧ |γ z| ≤ B ‖z.2‖)
    {C : ℝ} :
    let τ := timeMeasure T
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let X := (⨆ t : Icc 0 T, U.kineticSliceNorm t) + localEnergy τ U.size
    let P := ENNReal.ofReal massEstimateConstant
    ENNReal.ofReal C * ((4+2*P)*eLpNorm B 1 μ) ≤ (2:ℝ≥0∞)⁻¹ →
    (∀ V Z : Variables ℝ, V.Sobolev τ → Z.Sobolev τ →
      (fun z => H.p z+2*γ z*U.p z) =ᵐ[τ.prod (volume : Measure Space)] V.p+Z.p →
      H.potential =ᵐ[τ.prod (volume : Measure Space)] V.potential+Z.potential →
      X ≤ ENNReal.ofReal C * (ordinaryNorm τ V.kinetic+sourceNorm τ Z.kinetic)) →
    X ≤ 2*ENNReal.ofReal C*(ordinaryNorm τ f+P*ordinaryNorm τ F+P*sourceNorm τ J) := by
  intro τ μ X P hSmallness hEstimate
  let R (z : SpaceTime) := -(Ω z (U.q z))
  let k (z : SpaceTime) := 2*γ z*U.p z
  let L := localEnergy τ U.size
  obtain ⟨O,hO,hOp,_,hOψ,hOfin⟩ := exists_acousticOrdinaryFeedbackSource U H hH hU₂ hH₂ hγ
  have hX : X ≠ ⊤ := by
    have hP₀ : (fun z => H.p z+2*γ z*U.p z) =ᵐ[τ.prod (volume : Measure Space)] O.p+zeroSource.p :=
      Eventually.of_forall fun z => by simp [zeroSource,hOp]
    have hΨ₀ : H.potential =ᵐ[τ.prod (volume : Measure Space)] O.potential+zeroSource.potential :=
      Eventually.of_forall fun z => by simp [zeroSource,hOψ]
    have he := hEstimate O zeroSource hO (zeroSource_sobolev τ) hP₀ hΨ₀
    rw [zeroSource_cost,add_zero] at he
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hOfin) he
  have hk : AEStronglyMeasurable k (τ.prod (volume : Measure Space)) := by
    change AEStronglyMeasurable (fun z => 2*γ z*U.p z) _
    have hm : AEStronglyMeasurable U.p (τ.prod (volume : Measure Space)) := by
      have h := (WithLp.fstL 2 ℝ ℝ Space).continuous.comp_aestronglyMeasurable hU₂.1
      exact h
    exact (aestronglyMeasurable_const.mul hγ.1).mul hm
  have hMass' : IsMassSource τ ρ (F+(J+R)) H := by
    apply hMass.congr_raw
    exact Eventually.of_forall fun z => by simp only [Pi.add_apply,R,sub_eq_add_neg]
  obtain ⟨V,Z,hV,hZ,hVp,hZp,hHZ,hOrd,hWeighted⟩ :=
    exists_projected_acousticSplit τ hρ₀ hρ hSmall H hH hMass' f k hf hk hF (hJ.add hP)
  have hp : (fun z => H.p z+2*γ z*U.p z) =ᵐ[τ.prod (volume : Measure Space)] V.p+Z.p := by
    filter_upwards [hS] with z hz
    rw [Pi.add_apply,hVp,hZp]
    exact congrArg (· + k z) hz
  obtain ⟨hR,hkS,_⟩ := acoustic_radial_feedback_costs τ U hB hMono hCoeff
  have hZbound : sourceNorm τ Z.kinetic ≤
      P*sourceNorm τ J+((4+2*P)*eLpNorm B 1 μ)*L := calc
    _ ≤ sourceNorm τ k+P*sourceNorm τ (J+R) := hWeighted
    _ ≤ (4*eLpNorm B 1 μ*L)+P*(sourceNorm τ J+2*eLpNorm B 1 μ*L) :=
      add_le_add hkS (mul_le_mul' (le_refl P) ((sourceNorm_add_on_slab τ hJ.1 hP.1).trans
        (add_le_add le_rfl hR)))
    _ = _ := by simp only [mul_add,add_mul]; ac_rfl
  have hLX : L ≤ X := le_add_self
  have h := (hEstimate V Z hV hZ hp hHZ).trans
    (mul_le_mul' le_rfl (add_le_add hOrd hZbound))
  have hFinal : X ≤ ENNReal.ofReal C*(ordinaryNorm τ f+P*ordinaryNorm τ F+P*sourceNorm τ J) +
      (ENNReal.ofReal C*((4+2*P)*eLpNorm B 1 μ))*X := by
    refine h.trans ?_
    let D := (4+2*P)*eLpNorm B 1 μ
    calc
      _ ≤ ENNReal.ofReal C*((ordinaryNorm τ f+P*ordinaryNorm τ F)+(P*sourceNorm τ J+D*X)) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' (le_refl D) hLX)))
      _ = _ := by
        dsimp only [D]
        ring
  exact (absorb_finite_acoustic_feedback hX hSmallness hFinal).trans_eq (by rw [mul_assoc])

end ChaplyginBlowup.Acoustic
