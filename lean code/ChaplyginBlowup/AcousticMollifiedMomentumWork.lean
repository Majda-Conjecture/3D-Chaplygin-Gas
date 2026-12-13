import ChaplyginBlowup.AcousticCompactWorkFactors
import ChaplyginBlowup.AcousticSpatialDerivativeWork

/-! The time-integrable product in the closed radial momentum law comes
from the actual convolved pressure and potential rates. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

set_option maxHeartbeats 1600000 in
/-- The physical radial work is integrable on the original slab with
jointly integrable unsmoothed cutoff sources and flux. -/
theorem integrable_mollified_momentumWork {T R : ℝ} (hR : 0 < R) (κ : ScalarTest)
    {A : SpaceTime → Space} {B b p ψ : SpaceTime → ℝ}
    (hA : Integrable A ((timeMeasure T).prod volume))
    (hB : Integrable B ((timeMeasure T).prod volume))
    (hb : Integrable b ((timeMeasure T).prod volume))
    {K : Set Space} (hK : IsCompact K)
    (hP : Continuous p) (hΨ : Continuous ψ)
    (hQ : Continuous (fun z : SpaceTime => gradient (fun x => ψ (z.1,x)) z.2))
    (hsP : ∀ t ∈ Icc 0 T, ∀ x ∉ K, p (t,x) = 0)
    (hsΨ : ∀ t ∈ Icc 0 T, ∀ x ∉ K, ψ (t,x) = 0)
    (hsQ : ∀ t ∈ Icc 0 T, ∀ x ∉ K, gradient (fun y => ψ (t,y)) x = 0) :
    let dp (z : SpaceTime) := divergence (spatialConvolution κ (fun y => A (z.1,y))) z.2 +
      spatialConvolution κ (fun y => B (z.1,y)) z.2
    let dψ (z : SpaceTime) := spatialConvolution κ (fun y => b (z.1,y)) z.2
    Integrable (fun z : SpaceTime => radialWeight R z.2 *
      (dp z*dilation (fun x => ψ (z.1,x)) z.2+p z*dilation (fun x => dψ (z.1,x)) z.2))
      ((timeMeasure T).prod volume) := by
  intro dp dψ
  let τ := timeMeasure T
  let w (z : SpaceTime) := radialWeight R z.2
  let D (z : SpaceTime) := w z * dilation (fun x => ψ (z.1,x)) z.2
  let P (z : SpaceTime) := w z * p z
  let Q (i : Fin 3) (z : SpaceTime) := P z*z.2 i
  have hw : Continuous w := (radialWeight_lipschitz hR).continuous.comp continuous_snd
  have hD : Continuous D := hw.mul ((continuous_snd.inner hQ).add hΨ)
  have hPc : Continuous P := hw.mul hP
  have hQc (i : Fin 3) : Continuous (Q i) :=
    hPc.mul ((EuclideanSpace.proj i).continuous.comp continuous_snd)
  have hsD (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : D (t,x) = 0 := by
    change w (t,x) * (⟪x,gradient (fun y => ψ (t,y)) x⟫ + ψ (t,x)) = 0
    rw [hsΨ t ht x hx,hsQ t ht x hx,inner_zero_right,add_zero,mul_zero]
  have hsPc (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : P (t,x) = 0 := by
    simp [P,hsP t ht x hx]
  have hsQc (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : Q i (t,x) = 0 := by
    simp [Q,hsPc t ht x hx]
  obtain ⟨C,hC,hCD⟩ := exists_ae_bound_of_continuousOn_common_support hK hD.continuousOn hsD
  obtain ⟨C₁,hC₁,hCP⟩ := exists_ae_bound_of_continuousOn_common_support hK hPc.continuousOn hsPc
  have hDiv := integrable_mul_divergence_spatialConvolution κ hA hK hC hD.aestronglyMeasurable hCD
  have hSource := integrable_mul_spatialConvolution κ hB hK hC hD.aestronglyMeasurable hCD
  have hPot := integrable_mul_spatialConvolution κ hb hK hC₁ hPc.aestronglyMeasurable hCP
  have hGradient (i : Fin 3) : Integrable (fun z : SpaceTime => Q i z *
      gradient (fun x => dψ (z.1,x)) z.2 i) (τ.prod volume) := by
    obtain ⟨C₂,hC₂,hCQ⟩ := exists_ae_bound_of_continuousOn_common_support hK (hQc i).continuousOn (hsQc i)
    exact integrable_mul_gradient_spatialConvolution κ hb hK hC₂ (hQc i).aestronglyMeasurable hCQ i
  have hSum := integrable_finsetSum Finset.univ (fun i _ => hGradient i)
  apply (((hDiv.add hSource).add hPot).add hSum).congr
  exact Eventually.of_forall fun z => by
    simp only [Pi.add_apply,dp,dilation,PiLp.inner_apply,Real.inner_apply,
      D,P,Q,w]
    rw [Finset.sum_congr rfl (fun i _ => show radialWeight R z.2 * p z * z.2 i *
      gradient (fun x => dψ (z.1,x)) z.2 i =
      (radialWeight R z.2*p z) * (z.2 i * gradient (fun x => dψ (z.1,x)) z.2 i) by ring),
      ← Finset.mul_sum]
    ring

end ChaplyginBlowup.Acoustic
