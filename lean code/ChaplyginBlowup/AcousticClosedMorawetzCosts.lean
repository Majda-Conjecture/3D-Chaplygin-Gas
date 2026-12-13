import ChaplyginBlowup.AcousticClosedBulkCost
import ChaplyginBlowup.AcousticClosedSphereCost
import ChaplyginBlowup.AcousticSignedMomentumCosts

/-! The actual nonnegative ball, tangential and sphere costs from the
signed radial law on a compactly localized weak acoustic approximation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 2000000 in
/-- The spatially mollified signed identity gives the original radial
bulk and sphere costs with the true forcing work and endpoint momenta. -/
theorem closedMorawetz_positive_costs {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space} (hm : Measurable c)
    (hc : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, 0 < c (t,x))
    (hp : Continuous p) (hψ : Continuous ψ)
    (hq : Continuous (fun z : SpaceTime => gradient (fun x => ψ (z.1,x)) z.2))
    {K : Set Space} (hK : IsCompact K)
    (hS : ∀ t ∈ Icc 0 T, ∀ x ∉ K,
      p (t,x) = 0 ∧ ψ (t,x) = 0 ∧ gradient (fun y => ψ (t,y)) x = 0) :
    let τ := timeMeasure T
    let U := Variables.ofFields p ψ
    let F := Variables.ofFields G f
    let V (t : ℝ) := morawetzVolumeRate R (fun x => c (t,x)) (fun x => p (t,x))
      (fun x => ψ (t,x)) (fun x => f (t,x)) (fun x => G (t,x)) (fun x => v (t,x))
    let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x))
      (fun x => ψ (z.1,x)) (fun x => v (z.1,x)) z.2
    let s (t : ℝ) := (1/(2*R^2))*∫ x, (c (t,x))⁻¹*(ψ (t,x))^2 ∂surfaceMeasure R
    let M (t : ℝ) := ∫ x, radialWeight R x * (p (t,x)*dilation (fun y => ψ (t,y)) x)
    let rate (t : ℝ) := (∫ x, V t x)-s t
    (∀ᵐ t ∂τ, Integrable (V t) volume) →
    Integrable rate τ → (∫ t in 0..T, rate t) = M T-M 0 →
    bulkMass τ R c U + surfaceMass τ R c U ≤ ‖M 0‖ₑ+‖M T‖ₑ+
      ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R U F (t,x)‖ₑ) ∂volume ∂τ := by
  intro τ U F V r s M rate hV hRate hInt
  let B (z : SpaceTime) := radialBulk R (c z)⁻¹ ((c z)^3) (p z) z.2 (U.q z)
  let b (t : ℝ) := ∫ x, B (t,x)
  obtain ⟨hB,hBi,hB₀,hBulk⟩ := closedBulkCost_integrable hR U hc hn hp hq hK <|
    fun t ht x hx => ⟨(hS t ht x hx).1,(hS t ht x hx).2.2⟩
  obtain ⟨hSi,hS₀,hSphere⟩ := closedSphereCost_integrable hT hR U hm hc hn hψ hK <|
    fun t ht x hx => (hS t ht x hx).2.1
  have hSplit : (fun t => rate t+b t+s t) =ᵐ[τ] fun t => ∫ x, r (t,x)+momentumWork R U F (t,x) := by
    filter_upwards [hV,hB.prod_right_ae] with t ht hBt
    change Integrable (fun x => B (t,x)) volume at hBt
    change ((∫ x, V t x)-s t)+(∫ x, B (t,x))+s t = _
    rw [sub_add_eq_add_sub,sub_add_cancel,← integral_add ht hBt]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change V t x+B (t,x) = r (t,x)+momentumWork R (.ofFields p ψ) (.ofFields G f) (t,x)
      rw [momentumWork_ofFields]
      simp only [V,B,r,U,morawetzVolumeRate,Variables.ofFields]
      ring
  have hRint : (∫ t, rate t ∂τ) = M T-M 0 := by
    rw [intervalIntegral.integral_of_le hT] at hInt
    exact hInt
  rw [hBulk,hSphere]
  exact signedMomentum_positive_costs hRate hBi hSi hB₀ hS₀ hRint hSplit

end ChaplyginBlowup.Acoustic
