import ChaplyginBlowup.ClosedSlowRayLabelCoefficients
import ChaplyginBlowup.ExactPacketSlowRayMatrices
import ChaplyginBlowup.ExactPacketParticleHistoryAction
import ChaplyginBlowup.RayClosedHistoryTraceVariation
import ChaplyginBlowup.RayHistoryFamilyPower
import ChaplyginBlowup.TransverseHistoryExactParticleFlow

/-! The actual history comparison on slow particles. A fixed power of
one low-order cap pays the label differences at every closed time. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

set_option maxHeartbeats 18500000 in
theorem closed_slow_ray_history_label_comparison
    {μ L T P seedTime absolute budget : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (hL : 0 < L) (last : L ≤ μ*T) (hL₁ : L ≤ 1) (hP : 2 ≤ P) (time : L⁻¹ ≤ P)
    (rates : SlowParticleRayMatrices μ L f Φ)
    (action : SlowParticleHistoryAction μ L seedTime absolute budget f Φ)
    (coeff : SlowRayLabelCoefficientBounds μ T P f Φ)
    {m₀ : Space} (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (coord : ‖ξ‖ ≤ P)
    (u : Space → ℝ → Space) :
    let X := slowParticleMap μ Φ
    let Q := fixedTransverseFrame m₀ hn
    let Y (a : Space) := velocityJacobian X (L,a) (Q ξ)
    let V (w : SpaceTime) : Space := μ⁻¹ • f.v (w.1/μ) w.2
    let M (a : Space) (t : ℝ) := velocityJacobian V (flowLift X (t,a))
    let H (a : Space) (t : ℝ) := slowPressureSpatialHessian μ f (t,Φ (t/μ) a)
    let m (a : Space) (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
    (∀ a, ∃ hH : ContinuousOn (H a) (Icc 0 L), IsTransverseH1History hL hH (M a) (m a) (Y a) (u a)) →
    ∀ a b t, t ∈ Icc 0 L → ‖u b t-u a t‖ ≤ P^34*‖b-a‖ := by
  intro X Q Y V M H m histories a b t ht
  let labels : Fin 2 → Space := ![a,b]
  let δ := P*‖b-a‖
  let K := 2*(1+L^2)*(P*(1+P*L))^2
  let C := 2*P*(1+L)^2+3*P^2*L^2
  let R := K*(P^2*(1+L)^2+P^3*L^2)*(‖ξ‖/Real.sqrt L)
  let W := (P*K*C+1)*R
  let D := P*W+(P+9*P^2)*(P*R)
  have p₁ : 1 ≤ P := one_le_two.trans hP
  have p₀ : 0 ≤ P := zero_le_one.trans p₁
  have hδ : 0 ≤ δ := mul_nonneg p₀ (norm_nonneg _)
  have sub : Icc (0:ℝ) L ⊆ Icc 0 (μ*T) := Icc_subset_Icc_right last
  have onto (y : Space) (hy : ⟪m₀,y⟫_ℝ = 0) : ∃ w, Q w = y := by
    change y ∈ Set.range Q
    rwa [range_fixedTransverseFrame m₀ hn]
  have tangent (w : EuclideanSpace ℝ (Fin 2)) : ⟪m₀,Q w⟫_ℝ = 0 := by
    have h : Q w ∈ Set.range Q := ⟨w,rfl⟩
    rwa [range_fixedTransverseFrame m₀ hn] at h
  obtain ⟨_hL,_K,_hK,_cost,forms⟩ := action
  choose hH formBounds coercive using forms
  have compare := closed_history_label_trace_variation (X := X) (v := V) hL (by linarith only [hP]) hδ hn
    labels Q ξ onto tangent (fun i => H (labels i)) (fun i => u (labels i)) (fun i => hH (labels i))
  have hCompare : ‖u b t-u a t‖ ≤ (W/Real.sqrt L+Real.sqrt L*D)*δ := by
    apply compare _ _ _ _ _ _ _ _ _ t ht
    · exact fun i s hs => (rates.2.2 (labels i) s hs).1
    · exact fun i s hs => (rates.2.2 (labels i) s hs).2.2.1
    · exact fun i s hs => ((rates.2.2 (labels i) s hs).2.2.2.2.1).continuousWithinAt
    · exact fun i s hs => ((rates.2.2 (labels i) s hs).2.2.2.2.2 m₀ hn).2.2.continuousWithinAt
    · intro i s hs
      have z := (coeff s (sub hs)).1 (labels i)
      exact ⟨z.2.1,z.2.2.1⟩
    · intro i s hs
      have z := (coeff s (sub hs)).1 (labels i)
      exact ⟨z.1,z.2.2.2.1,z.2.2.2.2⟩
    · intro s hs
      have z := (coeff s (sub hs)).2 a b
      exact ⟨z.1,z.2.2.2.1,z.2.2.2.2⟩
    · exact fun i w hw => (coercive (labels i) w hw).1
    · intro i
      obtain ⟨_,h⟩ := histories (labels i)
      exact h
  have hR₀ : 0 ≤ R := by dsimp only [R,K]; positivity
  have hR₁ : R ≤ P^16 := by
    simpa only [pow_one] using history_reference_coefficient_le_power 1 hP hL hL₁
      p₀ p₀ p₀ (norm_nonneg ξ) (by simpa only [pow_one] using le_rfl (a := P))
      (by simpa only [pow_one] using le_rfl (a := P)) (by simpa only [pow_one] using le_rfl (a := P))
      (by simpa only [pow_one] using coord) (by simpa only [pow_one] using time)
  have hCost := (history_family_budgets_le_power 1 16 (Kh := P) hL hL₁ hP
    (by simpa only [pow_one] using time) hR₀ hR₁).2.2.2.2.2.2
  have hCost' : (W*P)/Real.sqrt L+Real.sqrt L*(D*P) ≤ P^34 := by
    convert hCost using 1
    dsimp only [W,D,K,C]
    simp only [pow_one]
    ring
  calc
    _ ≤ (W/Real.sqrt L+Real.sqrt L*D)*δ := hCompare
    _ = ((W*P)/Real.sqrt L+Real.sqrt L*(D*P))*‖b-a‖ := by dsimp only [δ]; ring
    _ ≤ P^34*‖b-a‖ := mul_le_mul_of_nonneg_right hCost' (norm_nonneg _)

end ChaplyginBlowup.Seed
