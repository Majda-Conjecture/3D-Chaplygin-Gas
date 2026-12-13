import ChaplyginBlowup.LagrangianMassAdjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Real.Sqrt

/-! Actual mass pairings against an inverse-square-root normalised tensor test. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

/-- The physical inverse-square-root normalisation transfers a weighted
pairing to an unweighted tensor pairing against the normalised velocity. -/
theorem normalisedTensor_pairing {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (r ψ : SpaceTime → Space) (a : ℝ → ℝ) (e : Space → Space)
    (hψ : ∀ᵐ z ∂slabVolume T,
      ψ (flowLift X z) = ((Real.sqrt (lagrangianMass X ρ z))⁻¹ * a z.1) • e z.2)
    (hPair : Integrable (fun y => ⟪r y, ψ y⟫) (slabMassMeasure T ρ)) :
    let f (z : SpaceTime) := Real.sqrt (lagrangianMass X ρ z) • r (flowLift X z)
    Integrable (fun z : SpaceTime => a z.1 * ⟪f z, e z.2⟫) (slabVolume T) ∧
      (∫ y, ⟪r y, ψ y⟫ ∂slabMassMeasure T ρ) =
        ∫ z : SpaceTime, a z.1 * ⟪f z, e z.2⟫ ∂slabVolume T := by
  intro f
  let w := lagrangianMass X ρ
  let d (z : SpaceTime) := (w z).toNNReal
  let P (y : SpaceTime) := ⟪r y, ψ y⟫
  have hdm : AEMeasurable d (slabVolume T) := measurable_real_toNNReal.comp_aemeasurable hwm
  have hi : Integrable (P ∘ flowLift X) ((slabVolume T).withDensity (fun z => d z)) :=
    hpres.integrable_comp_of_integrable hPair
  have hCalc :
      (fun z => w z * P (flowLift X z)) =ᵐ[slabVolume T] (fun z => a z.1 * ⟪f z, e z.2⟫) := by
    filter_upwards [hψ, hwp] with z hz hw
    have hS : 0 < Real.sqrt (w z) := Real.sqrt_pos.2 hw
    have he : w z * (Real.sqrt (w z))⁻¹ = Real.sqrt (w z) := by
      apply (mul_inv_eq_iff_eq_mul₀ hS.ne').2
      rw [← sq, Real.sq_sqrt hw.le]
    change w z * ⟪r (flowLift X z), ψ (flowLift X z)⟫ =
      a z.1 * ⟪Real.sqrt (w z) • r (flowLift X z), e z.2⟫
    rw [hz, real_inner_smul_right, real_inner_smul_left]
    change w z * (((Real.sqrt (w z))⁻¹ * a z.1) * ⟪r (flowLift X z), e z.2⟫) = _
    calc
      w z * (((Real.sqrt (w z))⁻¹ * a z.1) * ⟪r (flowLift X z), e z.2⟫) =
          (w z * (Real.sqrt (w z))⁻¹) * (a z.1 * ⟪r (flowLift X z), e z.2⟫) := by ring
      _ = _ := by rw [he]; ring
  have hD : (fun z => d z • (P ∘ flowLift X) z) =ᵐ[slabVolume T] fun z => w z * P (flowLift X z) := by
    filter_upwards [hwp] with z hz
    change 0 < w z at hz
    simp only [d, NNReal.smul_def, Real.coe_toNNReal _ hz.le, smul_eq_mul, Function.comp_apply]
  refine ⟨((integrable_withDensity_iff_integrable_smul₀ hdm).mp hi).congr (hD.trans hCalc), ?_⟩
  calc
    _ = ∫ z, w z * P (flowLift X z) ∂slabVolume T :=
      integral_mass_pullback hpres hwm (hwp.mono fun _ hz => hz.le) hPair.aestronglyMeasurable
    _ = _ := integral_congr_ae hCalc

end ChaplyginBlowup.Acoustic
