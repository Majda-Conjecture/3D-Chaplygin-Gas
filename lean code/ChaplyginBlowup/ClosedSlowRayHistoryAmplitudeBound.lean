import ChaplyginBlowup.ClosedSlowRayHistoryLabelComparison
import ChaplyginBlowup.RayClosedHistoryAmplitudeBound

/-! Pay the absolute history trace with the same closed low-order
coefficient and endpoint budgets as the label difference. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

set_option maxHeartbeats 17000000 in
theorem closed_slow_ray_history_amplitude_bound
    {μ L T P seedTime absolute budget : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (hL : 0 < L) (last : L ≤ μ*T) (hL₁ : L ≤ 1) (hP : 2 ≤ P) (time : L⁻¹ ≤ P)
    (rates : SlowParticleRayMatrices μ L f Φ)
    (action : SlowParticleHistoryAction μ L seedTime absolute budget f Φ)
    (coeff : SlowRayLabelCoefficientBounds μ T P f Φ)
    {m₀ : Space} (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (coord : ‖ξ‖ ≤ P)
    (a : Space) (u : ℝ → Space) :
    let X := slowParticleMap μ Φ
    let Q := fixedTransverseFrame m₀ hn
    let Y := velocityJacobian X (L,a) (Q ξ)
    let V (w : SpaceTime) : Space := μ⁻¹ • f.v (w.1/μ) w.2
    let M (t : ℝ) := velocityJacobian V (flowLift X (t,a))
    let H (t : ℝ) := slowPressureSpatialHessian μ f (t,Φ (t/μ) a)
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
    (∃ hH : ContinuousOn H (Icc 0 L), IsTransverseH1History hL hH M m Y u) →
    ∀ t ∈ Icc 0 L, ‖u t‖ ≤ P^34 := by
  intro X Q Y V M H m history
  let K := 2*(1+L^2)*(P*(1+P*L))^2
  let R := K*(P^2*(1+L)^2+P^3*L^2)*(‖ξ‖/Real.sqrt L)
  have p₁ : 1 ≤ P := one_le_two.trans hP
  have p₀ : 0 ≤ P := zero_le_one.trans p₁
  have sub : Icc (0:ℝ) L ⊆ Icc 0 (μ*T) := Icc_subset_Icc_right last
  have onto (y : Space) (hy : ⟪m₀,y⟫_ℝ = 0) : ∃ w, Q w = y := by
    change y ∈ Set.range Q
    rwa [range_fixedTransverseFrame m₀ hn]
  have tangent (w : EuclideanSpace ℝ (Fin 2)) : ⟪m₀,Q w⟫_ℝ = 0 := by
    have h : Q w ∈ Set.range Q := ⟨w,rfl⟩
    rwa [range_fixedTransverseFrame m₀ hn] at h
  obtain ⟨_,_,_,_,forms⟩ := action
  obtain ⟨hH,_,hCoercive⟩ := forms a
  have comparison := closed_history_amplitude_bound (X := X) (v := V) (a := a)
    hL (zero_lt_two.trans_le hP) hn Q ξ onto tangent H u hH
    (fun t ht => (rates.2.2 a t ht).1) (fun t ht => (rates.2.2 a t ht).2.2.1)
    (fun t ht => ((rates.2.2 a t ht).2.2.2.2.1).continuousWithinAt)
    (fun t ht => ((rates.2.2 a t ht).2.2.2.2.2 m₀ hn).2.2.continuousWithinAt)
    (fun t ht => let z := (coeff t (sub ht)).1 a; ⟨z.2.1,z.2.2.1⟩)
    (fun t ht => let z := (coeff t (sub ht)).1 a; ⟨z.1,z.2.2.2.1,z.2.2.2.2⟩)
    (fun w hw => (hCoercive w hw).1) (let ⟨_,h⟩ := history; h)
  have hR₀ : 0 ≤ R := by dsimp only [R,K]; positivity
  have hR₁ : R ≤ P^16 := by
    simpa only [pow_one] using history_reference_coefficient_le_power 1 hP hL hL₁
      p₀ p₀ p₀ (norm_nonneg ξ) (by simpa only [pow_one] using le_rfl (a := P))
      (by simpa only [pow_one] using le_rfl (a := P)) (by simpa only [pow_one] using le_rfl (a := P))
      (by simpa only [pow_one] using coord) (by simpa only [pow_one] using time)
  have cap := (history_family_budgets_le_power 1 16 (Kh := P) hL hL₁ hP
    (by simpa only [pow_one] using time) hR₀ hR₁).2.2.1
  exact fun t ht => (comparison t ht).trans (by simpa only [pow_one] using cap)

end ChaplyginBlowup.Seed
