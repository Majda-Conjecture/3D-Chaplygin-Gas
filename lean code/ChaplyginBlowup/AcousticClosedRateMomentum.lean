import ChaplyginBlowup.AcousticSpatialMomentumRate
import ChaplyginBlowup.TimeAbsoluteContinuitySpatialIntegral

/-! The original radial momentum increment on a closed interval with
absolutely continuous time slices and the real acoustic rates. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 1600000 in
/-- Integrate the physical radial momentum law in time. The volume force
terms and the signed sphere term are those of the original spatial law. -/
theorem momentum_integral_of_closed_rates {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R)
    {c p ψ f G dp dψ : SpaceTime → ℝ} {v : SpaceTime → Space} :
    let τ := (volume : Measure ℝ).restrict (Ioc a b)
    let q (t : ℝ) := gradient (fun x => ψ (t,x))
    let M (z : SpaceTime) := radialWeight R z.2 * (p z*dilation (fun x => ψ (z.1,x)) z.2)
    let W (z : SpaceTime) := radialWeight R z.2 *
      (dp z*dilation (fun x => ψ (z.1,x)) z.2+p z*dilation (fun x => dψ (z.1,x)) z.2)
    let V (t : ℝ) := (∫ x, morawetzVolumeRate R (fun y => c (t,y)) (fun y => p (t,y))
      (fun y => ψ (t,y)) (fun y => f (t,y)) (fun y => G (t,y)) (fun y => v (t,y)) x) -
      (1/(2*R^2))*∫ x, (c (t,x))⁻¹*(ψ (t,x))^2 ∂surfaceMeasure R
    (∀ x, AbsolutelyContinuousOnInterval (fun t => p (t,x)) a b) →
    (∀ x, AbsolutelyContinuousOnInterval (fun t => ψ (t,x)) a b) →
    (∀ x (i : Fin 3), AbsolutelyContinuousOnInterval (fun t => q t x i) a b) →
    (∀ x, ∀ᵐ t ∂τ, HasDerivAt (fun r => p (r,x)) (dp (t,x)) t) →
    (∀ x, ∀ᵐ t ∂τ, HasDerivAt (fun r => ψ (r,x)) (dψ (t,x)) t) →
    (∀ x, ∀ᵐ t ∂τ, HasDerivAt (fun r => q r x) (gradient (fun y => dψ (t,y)) x) t) →
    (∀ᵐ t ∂τ,
      ContDiff ℝ 1 (fun x => c (t,x)) ∧ (∀ x, c (t,x) ≠ 0) ∧ ContDiff ℝ 1 (fun x => v (t,x)) ∧
      ContDiff ℝ ∞ (fun x => p (t,x)) ∧ HasCompactSupport (fun x => p (t,x)) ∧
      ContDiff ℝ ∞ (fun x => ψ (t,x)) ∧ HasCompactSupport (fun x => ψ (t,x)) ∧
      Continuous (fun x => dp (t,x)) ∧ ContDiff ℝ 1 (fun x => dψ (t,x)) ∧
      Differentiable ℝ (fun x => f (t,x)) ∧
      (∀ x, dp (t,x) = divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (q t y) (p (t,y))) x + G (t,x)) ∧
      (∀ x, dψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x)) + f (t,x))) →
    Integrable W (τ.prod volume) →
    Integrable (fun x => M (a,x)) volume → Integrable (fun x => M (b,x)) volume →
    Integrable V τ ∧ (∫ t in a..b, V t) = (∫ x, M (b,x)) - ∫ x, M (a,x) := by
  intro τ q M W V hP hΨ hQ hDP hDψ hDQ hSpatial hW hM₀ hM₁
  have hAC (x : Space) : AbsolutelyContinuousOnInterval (fun t => M (t,x)) a b := by
    have hPair (i : Fin 3) : AbsolutelyContinuousOnInterval (fun t => x i * q t x i) a b :=
      (hQ x i).const_mul (x i)
    have hInner : AbsolutelyContinuousOnInterval (fun t => ⟪x,q t x⟫) a b := by
      simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
      exact ((hPair 0).fun_add (hPair 1)).fun_add (hPair 2)
    have hd : AbsolutelyContinuousOnInterval (fun t => dilation (fun y => ψ (t,y)) x) a b :=
      hInner.fun_add (hΨ x)
    change AbsolutelyContinuousOnInterval (fun t => radialWeight R x *
      (p (t,x)*dilation (fun y => ψ (t,y)) x)) a b
    exact ((hP x).fun_mul hd).const_mul (radialWeight R x)
  have hDeriv (x : Space) : ∀ᵐ t ∂τ, HasDerivAt (fun r => M (r,x)) (W (t,x)) t := by
    filter_upwards [hDP x,hDψ x,hDQ x] with t ht hψt hqt
    have hInner := (innerSL ℝ x).hasFDerivAt.comp_hasDerivAt t hqt
    have hd : HasDerivAt (fun r => dilation (fun y => ψ (r,y)) x) (dilation (fun y => dψ (t,y)) x) t :=
      hInner.add hψt
    change HasDerivAt (fun r => radialWeight R x*(p (r,x)*dilation (fun y => ψ (r,y)) x))
      (radialWeight R x*(dp (t,x)*dilation (fun y => ψ (t,y)) x +
        p (t,x)*dilation (fun y => dψ (t,y)) x)) t
    exact (ht.mul hd).const_mul (radialWeight R x)
  have hInt : (∫ t in a..b, ∫ x, W (t,x)) = (∫ x, M (b,x)) - ∫ x, M (a,x) :=
    integral_spatial_sub_eq_of_absoluteContinuity hab (Eventually.of_forall hAC)
      (Eventually.of_forall hDeriv) hW hM₀ hM₁
  have hRate : (fun t => ∫ x, W (t,x)) =ᵐ[τ] V := by
    filter_upwards [hSpatial] with t hS
    obtain ⟨hC,hc₀,hv,hP₁,hP₂,hψ₁,hψ₂,hDp,hDψ,hf,hpRate,hψRate⟩ := hS
    let P : ScalarTest := ⟨fun x => p (t,x),hP₁,hP₂,fun _ _ => trivial⟩
    let Ψ : ScalarTest := ⟨fun x => ψ (t,x),hψ₁,hψ₂,fun _ _ => trivial⟩
    exact (spatial_momentumRate_integral (f := fun x => f (t,x)) (G := fun x => G (t,x))
      (dp := fun x => dp (t,x)) (dψ := fun x => dψ (t,x))
      hR hC hc₀ hv P Ψ hDp hDψ hf hpRate hψRate).2
  refine ⟨hW.integral_prod_left.congr hRate,?_⟩
  rw [intervalIntegral.integral_of_le hab,← integral_congr_ae hRate,← intervalIntegral.integral_of_le hab]
  exact hInt

end ChaplyginBlowup.Acoustic
