import ChaplyginBlowup.AcousticClosedRateEnergy
import ChaplyginBlowup.AcousticMollifiedEnergyWork
import ChaplyginBlowup.AcousticMollifiedTraceSupport
import ChaplyginBlowup.AcousticSpatialGradientTimeRate
import ChaplyginBlowup.AcousticSpatialPressureTimeRates

/-! The closed energy identity for the actual pure spatial convolution
of a compactly localized weak solution. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Interval Pointwise RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

set_option maxHeartbeats 3400000 in
/-- Integrate the acoustic energy of one spatial convolution of both weak
equations on every closed subinterval of the original slab. The spatial trace,
coefficient work and sources are the same on every subinterval. -/
theorem WeakBalanceOn.energy_integral_spatialConvolution_subintervals {T : ℝ}
    (hT : 0 < T) (κ : ScalarTest)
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
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0) :
    let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le P z.1 y) z.2
    let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Ψ z.1 y) z.2
    let q (t : ℝ) := gradient (fun x => ψ (t,x))
    let dp (z : SpaceTime) := divergence (spatialConvolution κ (fun y => A (z.1,y))) z.2 +
      spatialConvolution κ (fun y => B (z.1,y)) z.2
    let dψ (z : SpaceTime) := spatialConvolution κ (fun y => b (z.1,y)) z.2
    let f (z : SpaceTime) := dψ z - scalarFlux (c z) (v z) (q z.1 z.2) (p z)
    let G (z : SpaceTime) := dp z - divergence (fun y => vectorFlux (c (z.1,y)) (v (z.1,y)) (q z.1 y) (p (z.1,y))) z.2
    let E (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) (q t x) (p (t,x))
    let V (t : ℝ) := ∫ x, coefficientRate (c (t,x)) (deriv (fun r => c (r,x)) t)
      (deriv (fun r => v (r,x)) t) (q t x) (p (t,x)) +
      ⟪vectorFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x)),gradient (fun y => f (t,y)) x⟫ +
      scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x))*G (t,x)
    Integrable V (timeMeasure T) ∧ ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      (∫ t in a..b, V t) = E b-E a := by
  intro p ψ q dp dψ f G E V
  obtain ⟨hS,hps,_⟩ := spatialConvolution_trace_common_support hT.le P κ hK hPs
  obtain ⟨_,hψs,hqs⟩ := spatialConvolution_trace_common_support hT.le Ψ κ hK hΨs
  let S := tsupport (κ : Space → ℝ)+K
  have hp₀ : Continuous p := continuous_spatialConvolution_trace hT.le P κ
  have hq₀ : Continuous (fun z : SpaceTime => q z.1 z.2) :=
    continuous_gradient_spatialConvolution_trace hT.le Ψ κ
  have hpS (t : ℝ) (x : Space) (hx : x ∉ S) : p (t,x) = 0 := by
    by_contra hn
    exact hx (hps t (subset_tsupport _ hn))
  have hWork := integrable_mollified_energyWork hT κ hA hB hb hS hc hv hn hp₀ hq₀
    (fun t _ => hpS t) (fun t _ => hqs t)
  let W := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have hE : ContinuousOn (fun z : SpaceTime => energy (c z) (v z) (q z.1 z.2) (p z)) W := by
    unfold energy
    exact continuousOn_const.mul
      ((((hc.continuousOn.inv₀ (fun z hz => hn z.1 hz.1 z.2)).mul (hq₀.continuousOn.norm.pow 2)).add
        ((hc.continuousOn.pow 3).mul (hp₀.continuousOn.pow 2))).sub
        ((continuousOn_const.mul hp₀.continuousOn).mul (hv.continuousOn.inner hq₀.continuousOn)))
  have hEnd (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable
      (fun x => energy (c (t,x)) (v (t,x)) (q t x) (p (t,x))) volume :=
    integrable_restrict_time_of_continuousOn_common_support hS hE
      (fun s _ x hx => by
        have hZ : q s x = 0 := hqs s x hx
        change energy (c (s,x)) (v (s,x)) (q s x) (p (s,x)) = 0
        rw [hZ,hpS s x hx]
        simp [energy]) ht
  have hcTime (x : Space) : ContDiffOn ℝ 1 (fun t => c (t,x)) (Icc 0 T) :=
    hc.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht,trivial⟩)
  have hvTime (x : Space) : ContDiffOn ℝ 1 (fun t => v (t,x)) (Icc 0 T) :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht,trivial⟩)
  have hpRate (x : Space) := hU.spatialPressure_timeRates hT P hP hu hB hA κ x
  have hψRate (x : Space) := hΨ.spatialPotential_timeRates hT Ψ hW hw hb κ x
  have hqRate (x : Space) := hΨ.spatialPotential_gradientTimeRate hT Ψ hW hw hb κ x
  have hSpatial : ∀ᵐ t ∂timeMeasure T,
      ContDiff ℝ 1 (fun x => c (t,x)) ∧ ContDiff ℝ 1 (fun x => v (t,x)) ∧
      ContDiff ℝ ∞ (fun x => p (t,x)) ∧ HasCompactSupport (fun x => p (t,x)) ∧
      ContDiff ℝ ∞ (fun x => ψ (t,x)) ∧ HasCompactSupport (fun x => ψ (t,x)) ∧
      Differentiable ℝ (fun x => f (t,x)) ∧
      (∀ x, dp (t,x) = divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (q t y) (p (t,y))) x + G (t,x)) ∧
      (∀ x, dψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x)) + f (t,x)) := by
    have hτ : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hτ,hb.prod_right_ae] with t ht hbt
    have hct : ContDiff ℝ 1 (fun x => c (t,x)) := contDiffOn_univ.mp <|
      hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨Ioc_subset_Icc_self ht,trivial⟩)
    have hvt : ContDiff ℝ 1 (fun x => v (t,x)) := contDiffOn_univ.mp <|
      hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨Ioc_subset_Icc_self ht,trivial⟩)
    have hpc := contDiff_spatialConvolution_trace_slice hT.le P κ t
    have hψc := contDiff_spatialConvolution_trace_slice hT.le Ψ κ t
    have hdψ := (spatialConvolution_smooth_of_locallyIntegrable κ hbt.locallyIntegrable).of_le
      (show (1:ℕ∞ω) ≤ ∞ by simp)
    have hFlux : ContDiff ℝ 1 (fun x => scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x))) := by
      exact ((hct.pow 3).mul (hpc.of_le (by simp))).sub
        (hvt.inner ℝ (smooth_gradient hψc |>.of_le (by simp)))
    refine ⟨hct,hvt,hpc,hS.of_isClosed_subset (isClosed_tsupport _) (hps t),
      hψc,hS.of_isClosed_subset (isClosed_tsupport _) (hψs t),
      (hdψ.sub hFlux).differentiable (by simp),?_,?_⟩
    · intro x
      dsimp only [G]
      ring
    · intro x
      dsimp only [f]
      ring
  have hWindow (a b : ℝ) (ha : a ∈ Icc 0 T) (hb' : b ∈ Icc 0 T) (hab : a ≤ b) :
      Integrable V ((volume : Measure ℝ).restrict (Ioc a b)) ∧
        (∫ t in a..b, V t) = E b-E a := by
    have hSub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb'.2
    have hUSub : uIcc a b ⊆ uIcc 0 T := by
      rw [uIcc_of_le hab,uIcc_of_le hT.le]
      exact hSub
    have hμ : (volume : Measure ℝ).restrict (Ioc a b) ≤ timeMeasure T :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc ha.1 hb'.2)
    exact energy_integral_of_closed_rates hab (c := c) (v := v) (p := p) (ψ := ψ)
      (dp := dp) (dψ := dψ) (f := f) (G := G)
      (fun x => (hcTime x).mono hSub) (fun x => (hvTime x).mono hSub)
      (fun t ht => hn t (hSub ht))
      (fun x => (hpRate x).1.mono hUSub) (fun x i => ((hψRate x).2.2 i).1.mono hUSub)
      (fun x => (hpRate x).2.filter_mono (ae_mono hμ)) (fun x => (hqRate x).filter_mono (ae_mono hμ))
      (hSpatial.filter_mono (ae_mono hμ)) (hWork.mono_measure (Measure.prod_mono hμ le_rfl)) (hEnd a ha) (hEnd b hb')
  exact ⟨(hWindow 0 T ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT.le).1,
    fun a b ha hb hab => (hWindow a b ha hb hab).2⟩

set_option maxHeartbeats 1200000 in
/-- Integrate the acoustic energy of one spatial convolution of both weak
equations through the original endpoints. The actual coefficient work and
the two convolved source terms are retained. -/
theorem WeakBalanceOn.energy_integral_spatialConvolution {T : ℝ}
    (hT : 0 < T) (κ : ScalarTest)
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
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0) :
    let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le P z.1 y) z.2
    let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Ψ z.1 y) z.2
    let q (t : ℝ) := gradient (fun x => ψ (t,x))
    let dp (z : SpaceTime) := divergence (spatialConvolution κ (fun y => A (z.1,y))) z.2 +
      spatialConvolution κ (fun y => B (z.1,y)) z.2
    let dψ (z : SpaceTime) := spatialConvolution κ (fun y => b (z.1,y)) z.2
    let f (z : SpaceTime) := dψ z - scalarFlux (c z) (v z) (q z.1 z.2) (p z)
    let G (z : SpaceTime) := dp z - divergence (fun y => vectorFlux (c (z.1,y)) (v (z.1,y)) (q z.1 y) (p (z.1,y))) z.2
    let E (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) (q t x) (p (t,x))
    let V (t : ℝ) := ∫ x, coefficientRate (c (t,x)) (deriv (fun r => c (r,x)) t)
      (deriv (fun r => v (r,x)) t) (q t x) (p (t,x)) +
      ⟪vectorFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x)),gradient (fun y => f (t,y)) x⟫ +
      scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x))*G (t,x)
    Integrable V (timeMeasure T) ∧ (∫ t in 0..T, V t) = E T-E 0 := by
  intro p ψ q dp dψ f G E V
  obtain ⟨hI,hEq⟩ := hU.energy_integral_spatialConvolution_subintervals hT κ hΨ P Ψ hP hW hu hw
    hA hB hb hK hPs hΨs hc hv hn
  exact ⟨hI,hEq 0 T ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT.le⟩

end ChaplyginBlowup.Acoustic
