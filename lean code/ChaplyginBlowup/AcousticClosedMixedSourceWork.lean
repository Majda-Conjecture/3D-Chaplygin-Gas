import ChaplyginBlowup.AcousticWeakMixedRadialBudget

/-! An almost everywhere identification of all three actual source
components changes neither the energy work nor the radial source work. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- Substitute the canonical split of the actual force in the energy and
radial laws of the same trace. Pressure, gradient and potential are all
identified on the original slab. -/
theorem closed_mixed_laws_of_source_components {T : ℝ} (hT : 0 ≤ T)
    {c p ψ G f : SpaceTime → ℝ} {v : SpaceTime → Space} (F W : Variables ℝ)
    (hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      G (t,x) = (F+W).p (t,x) ∧ gradient (fun y => f (t,y)) x = (F+W).q (t,x) ∧
      f (t,x) = (F+W).potential (t,x)) :
    let τ := timeMeasure T
    let U := Variables.ofFields p ψ
    let E (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))
    let D (z : SpaceTime) := coefficientRate (c z) (deriv (fun t => c (t,z.2)) z.1)
      (deriv (fun t => v (t,z.2)) z.1) (U.q z) (U.p z)
    let V := Variables.ofFields G f
    (∀ t ∈ Icc 0 T, (∫ r in 0..t, ∫ x, D (r,x)+energyWork c v U V (r,x)) = E t-E 0) →
    (∀ R : ℝ, 0 < R →
      let M (t : ℝ) := ∫ x, radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x)
      let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x))
        (fun x => ψ (z.1,x)) (fun x => v (z.1,x)) z.2
      bulkMass τ R c U+surfaceMass τ R c U ≤ ‖M 0‖ₑ+‖M T‖ₑ+
        ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R U V (t,x)‖ₑ) ∂volume ∂τ) →
    (∀ t ∈ Icc 0 T, (∫ r in 0..t, ∫ x, D (r,x)+energyWork c v U (F+W) (r,x)) = E t-E 0) ∧
    (∀ R : ℝ, 0 < R →
      let M (t : ℝ) := ∫ x, radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x)
      let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x))
        (fun x => ψ (z.1,x)) (fun x => v (z.1,x)) z.2
      bulkMass τ R c U+surfaceMass τ R c U ≤ ‖M 0‖ₑ+‖M T‖ₑ+
        ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R U (F+W) (t,x)‖ₑ) ∂volume ∂τ) := by
  intro τ U E D V hE hM
  have hWork : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      energyWork c v U V (t,x) = energyWork c v U (F+W) (t,x) ∧
        ∀ R : ℝ, momentumWork R U V (t,x) = momentumWork R U (F+W) (t,x) := by
    filter_upwards [hRep] with t htr
    filter_upwards [htr] with x hx
    obtain ⟨hp,hq,hf⟩ := hx
    change V.p (t,x) = (F+W).p (t,x) at hp
    change V.q (t,x) = (F+W).q (t,x) at hq
    change V.potential (t,x) = (F+W).potential (t,x) at hf
    refine ⟨?_,fun R => ?_⟩
    · simp only [energyWork,hp,hq]
    · simp only [momentumWork,Variables.radialTest,hp,hq,hf]
  constructor
  · intro t ht
    rw [← hE t ht]
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    have hμ : (volume : Measure ℝ).restrict (Ioc 0 t) ≤ τ :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
    filter_upwards [hWork.filter_mono (ae_mono hμ)] with r hr
    apply integral_congr_ae
    exact hr.mono fun x hx => congrArg (D (r,x)+·) hx.1.symm
  · intro R hR M r
    have hEq : (∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R U V (t,x)‖ₑ) ∂volume ∂τ) =
        ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R U (F+W) (t,x)‖ₑ) ∂volume ∂τ := by
      apply lintegral_congr_ae
      filter_upwards [hWork] with t ht
      apply lintegral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx.2 R]
    exact (hM R hR).trans_eq (congrArg (‖M 0‖ₑ+‖M T‖ₑ+·) hEq)

end ChaplyginBlowup.Acoustic
