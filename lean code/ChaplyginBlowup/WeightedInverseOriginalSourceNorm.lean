import ChaplyginBlowup.PhysicalWeightedNeumann
import ChaplyginBlowup.SlabJointCoefficientDifference
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Compare the actual density drive to the original weighted external
source measured in the physical norm of the Sobolev recursion. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 10000000 in
theorem norm_originalDensityDrive_le_weightedSourceSobolevNorm
    {T a R C : ℝ} {c f : SpaceTime → ℝ} {F : SpaceTime → Space}
    (hc : Measurable c)
    (hC : ∀ᵐ z ∂labelSlabMeasure T, |(c z)⁻¹| ≤ C)
    (D : JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space))
    (src : List Space → TimeL2 T EnergySpace)
    (hD : (D : SpaceTime → AcousticFibre) =ᵐ[labelSlabMeasure T] fun z =>
      energyPairMap ((c z)⁻¹^2*(conjugatingWeight a R z.2*f z),conjugatingWeight a R z.2 • F z))
    (hSrc : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x)))
    (m : ℕ) :
    ‖D‖ ≤ (C^2+1)*weightedInverseSourceSobolevNorm src m := by
  let e := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
  let D₀ := e.symm (src [])
  have hD₀ := productL2Slices_ae D₀
  change ∀ᵐ t ∂timeMeasure T, (e D₀ t : Space → AcousticFibre) =ᵐ[volume] fun x => D₀ (t,x) at hD₀
  rw [show e D₀ = src [] from e.apply_symm_apply _] at hD₀
  obtain ⟨L,hL,hLRep⟩ := exists_massToSoundDrive_L2 (T := T) (fun z => (c z)⁻¹)
    hc.inv.aestronglyMeasurable hC
  have hEq : D = L D₀ := by
    apply e.injective
    apply Lp.ext
    filter_upwards [productL2Slices_ae D,productL2Slices_ae (L D₀),
      Measure.ae_ae_eq_curry_of_prod hD,Measure.ae_ae_eq_curry_of_prod (hLRep D₀),hD₀,hSrc]
      with t hDt hLt hDr hLr hDt₀ hSt
    apply Lp.ext
    filter_upwards [hDt,hLt,hDr,hLr,hDt₀,hSt] with x h₁ h₂ h₃ h₄ h₅ h₆
    dsimp only [Function.curry] at h₃ h₄
    rw [h₁,h₂,h₃,h₄,← h₅,h₆]
    rfl
  let i : Fin 0 → Fin 3 := fun j => Fin.elim0 j
  have hEmpty : (List.ofFn i).map axis = [] :=
    List.eq_nil_of_length_eq_zero (by simp only [List.length_map,List.length_ofFn])
  have hBase := norm_coordinateWord_le_weightedInverseSourceSobolevNorm src (Nat.zero_le m) i
  rw [hEmpty] at hBase
  calc
    ‖D‖ = ‖L D₀‖ := congrArg norm hEq
    _ ≤ (C^2+1)*‖D₀‖ := L.le_of_opNorm_le hL _
    _ ≤ (C^2+1)*weightedInverseSourceSobolevNorm src m := by
      rw [show ‖D₀‖ = ‖src []‖ from e.symm.norm_map _]
      exact mul_le_mul_of_nonneg_left hBase (by positivity)

end ChaplyginBlowup.Acoustic
