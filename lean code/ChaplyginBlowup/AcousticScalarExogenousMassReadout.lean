import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.TimeSobolevTrace

/-! The scalar jet in the actual mass equation has the original
inhomogeneous representative at order zero. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
/-- Read the original scalar forcing from the finite ordered product
returned by the mass equation. The same symmetric force is available
before and after multiplication by the inverse sound-speed square. -/
theorem scalarExogenous_base_of_massSourceProduct
    {T a R : ℝ} (hT : 0 ≤ T) {c f : SpaceTime → ℝ} {u : SpaceTime → Space}
    (hc : ∀ (s : Icc (0:ℝ) T) x, c (s,x) ≠ 0)
    (D : List Space → TimeL2 T EnergySpace)
    (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ))
    (M : List Space → Trace T (HilbertSpatialL2 ℝ →L[ℝ] HilbertSpatialL2 ℝ))
    (hM : ∀ (s : Icc (0:ℝ) T) y, (M [] s y : Space → ℝ) =ᵐ[volume]
      fun x => ((c (s,x))^2)⁻¹*y x) :
    let τ := timeMeasure T
    let V (l : List Space) := (acousticScalarL2.compLpL 2 τ) (D l)
    (∀ᵐ t ∂τ, X [] t = orderedJetProduct (fun j => M j (projIcc 0 T hT t)) (fun j => V j t) []) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (D [] t x).fst = c (t,x)^2*weightedScalarBase a R c f u (t,x)) →
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x = weightedScalarBase a R c f u (t,x) := by
  intro τ V hX hD
  let p := projIcc 0 T hT
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hX,hD,acousticScalarL2.coeFn_compLpL (D []),hTime] with t hx hd hv ht
  have hs : (p t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT (Ioc_subset_Icc_self ht))
  rw [orderedJetProduct_nil] at hx
  change X [] t = M [] (p t) (V [] t) at hx
  change V [] t = acousticScalarL2 (D [] t) at hv
  rw [hx]
  filter_upwards [hM (p t) (V [] t),acousticScalarL2_ae (D [] t),hd] with x h₁ h₂ h₃
  change M [] (p t) (V [] t) x = ((c (p t,x))^2)⁻¹*V [] t x at h₁
  change acousticScalarL2 (D [] t) x = (D [] t x).fst at h₂
  have hC : c (t,x) ≠ 0 := by simpa only [hs] using hc (p t) x
  rw [h₁,hs,hv,h₂,h₃,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hC),one_mul]

end ChaplyginBlowup.Acoustic
