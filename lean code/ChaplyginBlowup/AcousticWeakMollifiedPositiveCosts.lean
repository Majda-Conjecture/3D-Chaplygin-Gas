import ChaplyginBlowup.AcousticWeakMollifiedMomentum
import ChaplyginBlowup.AcousticClosedMorawetzCosts

/-! The original positive radial costs for the actual pure spatial
convolution of a compactly localized weak solution. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Pointwise RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

set_option maxHeartbeats 2600000 in
/-- The actual compact weak approximation obeys the original bulk and
sphere inequality with the same pressure, potential, and rate sources. -/
theorem WeakBalanceOn.positive_costs_spatialConvolution {T R : ℝ}
    (hT : 0 < T) (hR : 0 < R) (κ : ScalarTest)
    {u w B b c : SpaceTime → ℝ} {A v : SpaceTime → Space}
    (hU : WeakBalanceOn (Ioo 0 T) u A B) (hΨ : WeakBalanceOn (Ioo 0 T) w 0 b)
    (P Ψ : Trace T ScalarL2)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT.le P t)
    (hW : ∀ᵐ t ∂timeMeasure T, (fun x => w (t,x)) =ᵐ[volume] traceToLp hT.le Ψ t)
    (hu : Integrable u ((timeMeasure T).prod volume)) (hw : Integrable w ((timeMeasure T).prod volume))
    (hA : Integrable A ((timeMeasure T).prod volume)) (hB : Integrable B ((timeMeasure T).prod volume))
    (hb : Integrable b ((timeMeasure T).prod volume))
    {K : Set Space} (hK : IsCompact K)
    (hPs : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ K → P t x = 0)
    (hΨs : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ K → Ψ t x = 0)
    (hm : Measurable c)
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, 0 < c (t,x)) :
    let τ := timeMeasure T
    let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le P z.1 y) z.2
    let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Ψ z.1 y) z.2
    let q (t : ℝ) := gradient (fun x => ψ (t,x))
    let dp (z : SpaceTime) := divergence (spatialConvolution κ (fun y => A (z.1,y))) z.2 +
      spatialConvolution κ (fun y => B (z.1,y)) z.2
    let dψ (z : SpaceTime) := spatialConvolution κ (fun y => b (z.1,y)) z.2
    let f (z : SpaceTime) := dψ z - scalarFlux (c z) (v z) (q z.1 z.2) (p z)
    let G (z : SpaceTime) := dp z - divergence (fun y => vectorFlux (c (z.1,y)) (v (z.1,y)) (q z.1 y) (p (z.1,y))) z.2
    let U := Variables.ofFields p ψ
    let F := Variables.ofFields G f
    let M (t : ℝ) := ∫ x, radialWeight R x * (p (t,x)*dilation (fun y => ψ (t,y)) x)
    let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x))
      (fun x => ψ (z.1,x)) (fun x => v (z.1,x)) z.2
    bulkMass τ R c U + surfaceMass τ R c U ≤ ‖M 0‖ₑ+‖M T‖ₑ+
      ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R U F (t,x)‖ₑ) ∂volume ∂τ := by
  intro τ p ψ q dp dψ f G U F M r
  obtain ⟨hS,hps,_⟩ := spatialConvolution_trace_common_support hT.le P κ hK hPs
  obtain ⟨_,hψs,hqs⟩ := spatialConvolution_trace_common_support hT.le Ψ κ hK hΨs
  let S := tsupport (κ : Space → ℝ)+K
  have hp₀ : Continuous p := continuous_spatialConvolution_trace hT.le P κ
  have hψ₀ : Continuous ψ := continuous_spatialConvolution_trace hT.le Ψ κ
  have hq₀ : Continuous (fun z : SpaceTime => q z.1 z.2) :=
    continuous_gradient_spatialConvolution_trace hT.le Ψ κ
  have hpS (t : ℝ) (x : Space) (hx : x ∉ S) : p (t,x) = 0 := by
    by_contra hn
    exact hx (hps t (subset_tsupport _ hn))
  have hψS (t : ℝ) (x : Space) (hx : x ∉ S) : ψ (t,x) = 0 := by
    by_contra hn
    exact hx (hψs t (subset_tsupport _ hn))
  have hτ : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hCoeff : ∀ᵐ t ∂τ, ContDiff ℝ 1 (fun x => c (t,x)) ∧
      (∀ x, c (t,x) ≠ 0) ∧ ContDiff ℝ 1 (fun x => v (t,x)) := by
    filter_upwards [hτ] with t ht
    have hct : ContDiff ℝ 1 (fun x => c (t,x)) := contDiffOn_univ.mp <|
      hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,trivial⟩)
    have hvt : ContDiff ℝ 1 (fun x => v (t,x)) := contDiffOn_univ.mp <|
      hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,trivial⟩)
    exact ⟨hct,fun x => (hn t ht x).ne',hvt⟩
  have hBalance := hU.momentum_integral_spatialConvolution hT hR κ hΨ P Ψ hP hW hu hw hA hB hb hK hPs hΨs hCoeff
  apply closedMorawetz_positive_costs hT.le hR (f := f) (G := G) (v := v) hm hc.continuousOn hn hp₀ hψ₀ hq₀
    hS (fun t _ x hx => ⟨hpS t x hx,hψS t x hx,hqs t x hx⟩) ?_ hBalance.1 hBalance.2
  filter_upwards [hCoeff,hA.prod_right_ae,hB.prod_right_ae,hb.prod_right_ae] with t ht hAt hBt hbt
  obtain ⟨hct,hcn,hvt⟩ := ht
  have hpc := contDiff_spatialConvolution_trace_slice hT.le P κ t
  have hψc := contDiff_spatialConvolution_trace_slice hT.le Ψ κ t
  have hdp : Continuous (fun x => dp (t,x)) := by
    have hF := spatialConvolution_smooth_of_locallyIntegrable κ hAt.locallyIntegrable
    have hG := spatialConvolution_smooth_of_locallyIntegrable κ hBt.locallyIntegrable
    exact (continuous_finsetSum Finset.univ (fun i _ => (EuclideanSpace.proj i).continuous.comp
      ((hF.continuous_fderiv (by simp)).clm_apply continuous_const))).add hG.continuous
  have hdψ := (spatialConvolution_smooth_of_locallyIntegrable κ hbt.locallyIntegrable).of_le
    (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)
  have hFlux : ContDiff ℝ 1 (fun x => scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x))) := by
    exact ((hct.pow 3).mul (hpc.of_le (by simp))).sub
      (hvt.inner ℝ (smooth_gradient hψc |>.of_le (by simp)))
  let P₀ : ScalarTest := ⟨fun x => p (t,x),hpc,hS.of_isClosed_subset (isClosed_tsupport _) (hps t),fun _ _ => trivial⟩
  let Ψ₀ : ScalarTest := ⟨fun x => ψ (t,x),hψc,hS.of_isClosed_subset (isClosed_tsupport _) (hψs t),fun _ _ => trivial⟩
  have hDp (x : Space) : dp (t,x) = divergence (fun y => vectorFlux (c (t,y)) (v (t,y))
      (gradient Ψ₀ y) (P₀ y)) x + G (t,x) := by
    change dp (t,x) = divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (q t y) (p (t,y))) x + G (t,x)
    dsimp only [G]
    ring
  have hDψ (x : Space) : dψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (gradient Ψ₀ x) (P₀ x) + f (t,x) := by
    change dψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x)) + f (t,x)
    dsimp only [f]
    ring
  exact (spatial_momentumRate_integral hR hct hcn hvt P₀ Ψ₀ hdp hdψ
    ((hdψ.sub hFlux).differentiable (by simp)) hDp hDψ).1

end ChaplyginBlowup.Acoustic
