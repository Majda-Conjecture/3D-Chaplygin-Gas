import ChaplyginBlowup.AcousticCoefficientWork
import ChaplyginBlowup.AcousticSpatialDerivativeWork

/-! Actual acoustic energy work for the same spatially mollified trace.
The two convolved rates use the unsmoothed cutoff flux and sources. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

set_option maxHeartbeats 1200000 in
/-- The energy work on the physical closed slab is integrable using L¹
cutoff rates and first actual coefficient derivatives on that slab. -/
theorem integrable_mollified_energyWork {T : ℝ} (hT : 0 < T) (κ : ScalarTest)
    {A v : SpaceTime → Space} {B b c p : SpaceTime → ℝ} {q : SpaceTime → Space}
    (hA : Integrable A ((timeMeasure T).prod volume))
    (hB : Integrable B ((timeMeasure T).prod volume))
    (hb : Integrable b ((timeMeasure T).prod volume))
    {K : Set Space} (hK : IsCompact K)
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (hP : Continuous p) (hQ : Continuous q)
    (hsP : ∀ t ∈ Icc 0 T, ∀ x ∉ K, p (t,x) = 0)
    (hsQ : ∀ t ∈ Icc 0 T, ∀ x ∉ K, q (t,x) = 0) :
    let dp (z : SpaceTime) := divergence (spatialConvolution κ (fun y => A (z.1,y))) z.2 +
      spatialConvolution κ (fun y => B (z.1,y)) z.2
    let dψ (z : SpaceTime) := spatialConvolution κ (fun y => b (z.1,y)) z.2
    Integrable (fun z : SpaceTime =>
      ⟪vectorFlux (c z) (v z) (q z) (p z),gradient (fun x => dψ (z.1,x)) z.2⟫ +
      scalarFlux (c z) (v z) (q z) (p z)*dp z +
      coefficientRate (c z) (deriv (fun r => c (r,z.2)) z.1)
        (deriv (fun r => v (r,z.2)) z.1) (q z) (p z)) ((timeMeasure T).prod volume) := by
  intro dp dψ
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let L (z : SpaceTime) := scalarFlux (c z) (v z) (q z) (p z)
  let N (z : SpaceTime) := vectorFlux (c z) (v z) (q z) (p z)
  let V (i : Fin 3) (z : SpaceTime) := N z i
  have hL : ContinuousOn L S := ((hc.continuousOn.pow 3).mul hP.continuousOn).sub
    (hv.continuousOn.inner hQ.continuousOn)
  have hN : ContinuousOn N S := ((hc.continuousOn.inv₀ (fun z hz => hn z.1 hz.1 z.2)).smul hQ.continuousOn).sub
    (hP.continuousOn.smul hv.continuousOn)
  have hV (i : Fin 3) : ContinuousOn (V i) S := (EuclideanSpace.proj i).continuous.comp_continuousOn hN
  have hLs (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : L (t,x) = 0 := by
    simp only [L,scalarFlux,hsP t ht x hx,hsQ t ht x hx,mul_zero,inner_zero_right,sub_zero]
  have hVs (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : V i (t,x) = 0 := by
    simp only [V,N,vectorFlux,hsP t ht x hx,hsQ t ht x hx,smul_zero,zero_smul,sub_zero,PiLp.zero_apply]
  obtain ⟨C,hC,hLC⟩ := exists_ae_bound_of_continuousOn_common_support hK hL hLs
  have hLm := aestronglyMeasurable_timeMeasure_prod_of_continuousOn hL
  have hDiv := integrable_mul_divergence_spatialConvolution κ hA hK hC hLm hLC
  have hSource := integrable_mul_spatialConvolution κ hB hK hC hLm hLC
  have hGrad (i : Fin 3) : Integrable (fun z : SpaceTime => V i z *
      gradient (fun x => dψ (z.1,x)) z.2 i) ((timeMeasure T).prod volume) := by
    obtain ⟨C₁,hC₁,hVC⟩ := exists_ae_bound_of_continuousOn_common_support hK (hV i) (hVs i)
    exact integrable_mul_gradient_spatialConvolution κ hb hK hC₁
      (aestronglyMeasurable_timeMeasure_prod_of_continuousOn (hV i)) hVC i
  have hSum := integrable_finsetSum Finset.univ (fun i _ => hGrad i)
  have hCoeff := integrable_mollified_coefficientRate hT hK hc hv hn hP hQ hsP hsQ
  apply ((hSum.add (hDiv.add hSource)).add hCoeff).congr
  exact Eventually.of_forall fun z => by
    simp only [Pi.add_apply,PiLp.inner_apply,Real.inner_apply,dp,L,V,N,mul_add]

end ChaplyginBlowup.Acoustic
