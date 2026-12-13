import ChaplyginBlowup.AcousticEnergyAbsoluteContinuity
import ChaplyginBlowup.AcousticIntegralBalance
import ChaplyginBlowup.TimeAbsoluteContinuitySpatialIntegral

/-! The closed-time acoustic energy balance using ordinary integrable
rates in time and the actual spatially smooth fields. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace Interval Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 1600000 in
/-- The exact energy increment for the same cutoff fields with absolutely
continuous time slices. Sources and observing time endpoints are unchanged. -/
theorem energy_integral_of_closed_rates {a b : ℝ} (hab : a ≤ b)
    {c p ψ f G dp dψ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hcTime : ∀ x, ContDiffOn ℝ 1 (fun t => c (t,x)) (Icc a b))
    (hvTime : ∀ x, ContDiffOn ℝ 1 (fun t => v (t,x)) (Icc a b))
    (hc₀ : ∀ t ∈ Icc a b, ∀ x, c (t,x) ≠ 0) :
    let τ := (volume : Measure ℝ).restrict (Ioc a b)
    let q (t : ℝ) := gradient (fun x => ψ (t,x))
    let dc (t : ℝ) (x : Space) := deriv (fun r => c (r,x)) t
    let dv (t : ℝ) (x : Space) := deriv (fun r => v (r,x)) t
    let E (z : SpaceTime) := energy (c z) (v z) (q z.1 z.2) (p z)
    let W (z : SpaceTime) :=
      ⟪vectorFlux (c z) (v z) (q z.1 z.2) (p z),gradient (fun x => dψ (z.1,x)) z.2⟫ +
      scalarFlux (c z) (v z) (q z.1 z.2) (p z)*dp z +
      coefficientRate (c z) (dc z.1 z.2) (dv z.1 z.2) (q z.1 z.2) (p z)
    let V (z : SpaceTime) :=
      coefficientRate (c z) (dc z.1 z.2) (dv z.1 z.2) (q z.1 z.2) (p z) +
      ⟪vectorFlux (c z) (v z) (q z.1 z.2) (p z),gradient (fun x => f (z.1,x)) z.2⟫ +
      scalarFlux (c z) (v z) (q z.1 z.2) (p z)*G z
    (∀ x, AbsolutelyContinuousOnInterval (fun t => p (t,x)) a b) →
    (∀ x (i : Fin 3), AbsolutelyContinuousOnInterval (fun t => q t x i) a b) →
    (∀ x, ∀ᵐ t ∂τ, HasDerivAt (fun r => p (r,x)) (dp (t,x)) t) →
    (∀ x, ∀ᵐ t ∂τ, HasDerivAt (fun r => q r x) (gradient (fun y => dψ (t,y)) x) t) →
    (∀ᵐ t ∂τ,
      ContDiff ℝ 1 (fun x => c (t,x)) ∧ ContDiff ℝ 1 (fun x => v (t,x)) ∧
      ContDiff ℝ ∞ (fun x => p (t,x)) ∧ HasCompactSupport (fun x => p (t,x)) ∧
      ContDiff ℝ ∞ (fun x => ψ (t,x)) ∧ HasCompactSupport (fun x => ψ (t,x)) ∧
      Differentiable ℝ (fun x => f (t,x)) ∧
      (∀ x, dp (t,x) = divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (q t y) (p (t,y))) x + G (t,x)) ∧
      (∀ x, dψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x)) + f (t,x))) →
    Integrable W (τ.prod volume) →
    Integrable (fun x => E (a,x)) volume → Integrable (fun x => E (b,x)) volume →
    Integrable (fun t => ∫ x, V (t,x)) τ ∧
      (∫ t in a..b, ∫ x, V (t,x)) = (∫ x, E (b,x)) - ∫ x, E (a,x) := by
  intro τ q dc dv E W V hP hQ hDP hDQ hSpatial hW hE₀ hE₁
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo a b := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), t ∈ Ioo a b
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hAC (x : Space) : AbsolutelyContinuousOnInterval (fun t => E (t,x)) a b :=
    energy_absolutelyContinuousOnInterval (by simpa only [uIcc_of_le hab] using hcTime x)
      (fun t ht => hc₀ t (by simpa only [uIcc_of_le hab] using ht) x)
      (by simpa only [uIcc_of_le hab] using hvTime x) (hP x) (hQ x)
  have hDeriv (x : Space) : ∀ᵐ t ∂τ, HasDerivAt (fun r => E (r,x)) (W (t,x)) t := by
    filter_upwards [hDP x,hDQ x,hTime] with t hpt hqt ht
    have hn : Icc a b ∈ 𝓝 t := Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
    have hct := ((hcTime x).differentiableOn (by simp)).differentiableAt hn
    have hvt := ((hvTime x).differentiableOn (by simp)).differentiableAt hn
    exact hasDerivWithinAt_univ.mp (energy_derivative (hc₀ t (Ioo_subset_Icc_self ht) x)
      hct.hasDerivAt.hasDerivWithinAt hvt.hasDerivAt.hasDerivWithinAt
      hqt.hasDerivWithinAt hpt.hasDerivWithinAt)
  have hInt : (∫ t in a..b, ∫ x, W (t,x)) = (∫ x, E (b,x)) - ∫ x, E (a,x) :=
    integral_spatial_sub_eq_of_absoluteContinuity hab (Eventually.of_forall hAC)
      (Eventually.of_forall hDeriv) hW hE₀ hE₁
  have hRate : (fun t => ∫ x, W (t,x)) =ᵐ[τ] fun t => ∫ x, V (t,x) := by
    filter_upwards [hSpatial,hTime,hW.prod_right_ae] with t hS ht hWt
    obtain ⟨hC,hv,hP₁,hP₂,hψ₁,hψ₂,hf,hpRate,hψRate⟩ := hS
    let P : ScalarTest := ⟨fun x => p (t,x),hP₁,hP₂,fun _ _ => trivial⟩
    let Ψ : ScalarTest := ⟨fun x => ψ (t,x),hψ₁,hψ₂,fun _ _ => trivial⟩
    exact (spatial_energyRate_integral (f := fun x => f (t,x)) (G := fun x => G (t,x))
      (dc := dc t) (dv := dv t) (dp := fun x => dp (t,x)) (dψ := fun x => dψ (t,x))
      hC (hc₀ t (Ioo_subset_Icc_self ht)) hv P Ψ hf hpRate hψRate hWt).2
  refine ⟨hW.integral_prod_left.congr hRate,?_⟩
  rw [intervalIntegral.integral_of_le hab,← integral_congr_ae hRate,← intervalIntegral.integral_of_le hab]
  exact hInt

end ChaplyginBlowup.Acoustic
