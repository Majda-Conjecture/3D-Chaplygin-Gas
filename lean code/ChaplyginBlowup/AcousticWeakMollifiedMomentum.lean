import ChaplyginBlowup.AcousticClosedRateMomentum
import ChaplyginBlowup.AcousticMollifiedMomentumWork
import ChaplyginBlowup.AcousticMollifiedTraceSupport
import ChaplyginBlowup.AcousticSpatialGradientTimeRate
import ChaplyginBlowup.AcousticSpatialPressureTimeRates

/-! The closed radial momentum identity for the actual pure spatial
convolution of a compactly localized weak solution. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Pointwise RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

set_option maxHeartbeats 2600000 in
/-- Integrate the radial momentum of one spatial convolution of both weak
equations through the original closed time endpoints. The two smoothed
physical sources occur in the bulk and the signed sphere term is retained. -/
theorem WeakBalanceOn.momentum_integral_spatialConvolution {T R : ℝ}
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
    (hCoeff : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 1 (fun x => c (t,x)) ∧
      (∀ x, c (t,x) ≠ 0) ∧ ContDiff ℝ 1 (fun x => v (t,x))) :
    let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le P z.1 y) z.2
    let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Ψ z.1 y) z.2
    let q (t : ℝ) := gradient (fun x => ψ (t,x))
    let dp (z : SpaceTime) := divergence (spatialConvolution κ (fun y => A (z.1,y))) z.2 +
      spatialConvolution κ (fun y => B (z.1,y)) z.2
    let dψ (z : SpaceTime) := spatialConvolution κ (fun y => b (z.1,y)) z.2
    let f (z : SpaceTime) := dψ z - scalarFlux (c z) (v z) (q z.1 z.2) (p z)
    let G (z : SpaceTime) := dp z - divergence (fun y => vectorFlux (c (z.1,y)) (v (z.1,y)) (q z.1 y) (p (z.1,y))) z.2
    let M (t : ℝ) := ∫ x, radialWeight R x * (p (t,x)*dilation (fun y => ψ (t,y)) x)
    let V (t : ℝ) := (∫ x, morawetzVolumeRate R (fun y => c (t,y)) (fun y => p (t,y))
      (fun y => ψ (t,y)) (fun y => f (t,y)) (fun y => G (t,y)) (fun y => v (t,y)) x) -
      (1/(2*R^2))*∫ x, (c (t,x))⁻¹*(ψ (t,x))^2 ∂surfaceMeasure R
    Integrable V (timeMeasure T) ∧ (∫ t in 0..T, V t) = M T-M 0 := by
  intro p ψ q dp dψ f G M V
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
  have hWork := integrable_mollified_momentumWork hR κ hA hB hb hS hp₀ hψ₀ hq₀
    (fun t _ => hpS t) (fun t _ => hψS t) (fun t _ => hqs t)
  have hM : Continuous (fun z : SpaceTime => radialWeight R z.2 *
      (p z*dilation (fun x => ψ (z.1,x)) z.2)) :=
    ((radialWeight_lipschitz hR).continuous.comp continuous_snd).mul
      (hp₀.mul ((continuous_snd.inner hq₀).add hψ₀))
  have hEnd (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable
      (fun x => radialWeight R x * (p (t,x)*dilation (fun y => ψ (t,y)) x)) volume :=
    integrable_restrict_time_of_continuousOn_common_support hS hM.continuousOn
      (fun s _ x hx => by simp only [hpS s x hx,zero_mul,mul_zero]) ht
  have hpRate (x : Space) := hU.spatialPressure_timeRates hT P hP hu hB hA κ x
  have hψRate (x : Space) := hΨ.spatialPotential_timeRates hT Ψ hW hw hb κ x
  have hqRate (x : Space) := hΨ.spatialPotential_gradientTimeRate hT Ψ hW hw hb κ x
  apply momentum_integral_of_closed_rates hT.le hR (c := c) (v := v) (p := p) (ψ := ψ)
    (dp := dp) (dψ := dψ) (f := f) (G := G) (fun x => (hpRate x).1) (fun x => (hψRate x).1)
    (fun x i => ((hψRate x).2.2 i).1) (fun x => (hpRate x).2) (fun x => (hψRate x).2.1)
    hqRate ?_ hWork (hEnd 0 ⟨le_rfl,hT.le⟩) (hEnd T ⟨hT.le,le_rfl⟩)
  filter_upwards [hCoeff,hA.prod_right_ae,hB.prod_right_ae,hb.prod_right_ae] with t hc hAt hBt hbt
  obtain ⟨hct,hcn,hvt⟩ := hc
  have hpc := contDiff_spatialConvolution_trace_slice hT.le P κ t
  have hψc := contDiff_spatialConvolution_trace_slice hT.le Ψ κ t
  have hdp : Continuous (fun x => dp (t,x)) := by
    have hF := spatialConvolution_smooth_of_locallyIntegrable κ hAt.locallyIntegrable
    have hG := spatialConvolution_smooth_of_locallyIntegrable κ hBt.locallyIntegrable
    exact (continuous_finsetSum Finset.univ (fun i _ => (EuclideanSpace.proj i).continuous.comp
      ((hF.continuous_fderiv (by simp)).clm_apply continuous_const))).add hG.continuous
  have hdψ := (spatialConvolution_smooth_of_locallyIntegrable κ hbt.locallyIntegrable).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hFlux : ContDiff ℝ 1 (fun x => scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x))) := by
    exact ((hct.pow 3).mul (hpc.of_le (by simp))).sub
      (hvt.inner ℝ (smooth_gradient hψc |>.of_le (by simp)))
  refine ⟨hct,hcn,hvt,hpc,hS.of_isClosed_subset (isClosed_tsupport _) (hps t),
    hψc,hS.of_isClosed_subset (isClosed_tsupport _) (hψs t),hdp,hdψ,
    (hdψ.sub hFlux).differentiable (by simp),?_,?_⟩
  · intro x
    dsimp only [G]
    ring
  · intro x
    dsimp only [f]
    ring

end ChaplyginBlowup.Acoustic
