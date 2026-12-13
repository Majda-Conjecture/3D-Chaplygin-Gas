import ChaplyginBlowup.WeightedCoupledHodgeBase
import ChaplyginBlowup.JacobiEulerianBaseNorms

/-! Same-solution base control after the weighted Neumann correction.
The trace of the acoustic component is taken from the total trace,
and the displacement and material rate come from its Jacobi solution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
theorem exists_weightedCoupledBaseTrace_bound {T I M K a A α r κ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hr : 0 ≤ r) (hκ : 0 < κ)
    {X v : SpaceTime → Space} {c f γ ρ b : SpaceTime → ℝ} {G : SpaceTime → Space}
    (D D' : SlabEnergy T) (hD' : ‖D'‖ ≤ 2*‖D‖)
    (L : SlabEnergy T →L[ℝ] Trace T EnergySpace) (hL : ‖L‖ ≤ 2*I)
    (Q : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
    (S : OrdinaryJacobiSolution X v ρ b (Q D'))
    (Y : AcousticDriveSolution T hT c v f G)
    (hW : (jointEnergyTrace hT.le (L D) : SpaceTime → AcousticFibre) =ᵐ[
      (timeMeasure T).prod (volume : Measure Space)] fun z =>
        energyPairMap (Y.state.p z,S.velocity z+Y.state.q z))
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)))
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x) ∧ ρ (t,x) ≤ A)
    (hVol : slabVolume T ≤ ENNReal.ofReal M • slabMassMeasure T ρ)
    (mγ : AEStronglyMeasurable γ (slabVolume T))
    (hγ : ∀ᵐ z ∂slabVolume T, |γ z| ≤ K)
    (hRate : ‖S.kinematics.Dξ‖ ≤ (α/κ)*‖Q D'‖)
    (hDispGeom : ‖S.kinematics.ξ‖ ≤ α*‖S.kinematics.Dξ‖) :
    let C := 1+2*((A/a)*‖acousticVectorL2‖)
    let B := Real.sqrt M*(1+K*α+(Real.pi/T)*α)*(α/κ)
    ∃ (U : Trace T SpatialL2) (Ξ V : TimeL2 T SpatialL2),
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le U t x = S.velocity (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Ξ t x = S.kinematics.ξ (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V t x = S.kinematics.Dξ (t,x)-γ (t,x) • S.kinematics.ξ (t,x)) ∧
      ‖U‖+‖Y.energyTrace‖+‖V‖+(Real.pi/T*Real.exp (-r/2))*‖Ξ‖ ≤ (C*(2*I)+2*B*‖Q‖)*‖D‖ := by
  intro C B
  obtain ⟨U,hUrep,hTrace⟩ :=
    Y.exists_weightedHodge_baseTrace ha hA (L D) hρ hRange S.velocity_divergence hW
  obtain ⟨Ξ,V,hΞrep,hVrep,hΞ,hV⟩ := S.exists_eulerianBaseNorms hM hK hVol mγ hγ
  refine ⟨U,Ξ,V,hUrep,hΞrep,hVrep,?_⟩
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let d := ‖S.kinematics.Dξ‖
  let p := Real.pi/T*Real.exp (-r/2)
  have hp : p ≤ Real.pi/T := by
    dsimp only [p]
    have hExp : Real.exp (-r/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp (div_nonneg Real.pi_pos.le hT.le)
  have hRateBound : ‖V‖+p*‖Ξ‖ ≤ B*‖Q D'‖ := calc
    _ ≤ Real.sqrt M*(d+K*(α*d))+(Real.pi/T)*(Real.sqrt M*(α*d)) :=
      add_le_add (hV.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDispGeom hK)) (Real.sqrt_nonneg _)))
        (mul_le_mul hp (hΞ.trans (mul_le_mul_of_nonneg_left hDispGeom (Real.sqrt_nonneg _)))
          (norm_nonneg _) (div_nonneg Real.pi_pos.le hT.le))
    _ = (Real.sqrt M*(1+K*α+(Real.pi/T)*α))*d := by ring
    _ ≤ (Real.sqrt M*(1+K*α+(Real.pi/T)*α))*((α/κ)*‖Q D'‖) :=
      mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = _ := by dsimp only [B]; ring
  have hWBound : ‖L D‖ ≤ (2*I)*‖D‖ := L.le_of_opNorm_le hL _
  have hQBound : ‖Q D'‖ ≤ ‖Q‖*(2*‖D‖) :=
    (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hD' (norm_nonneg _))
  calc
    _ = ‖U‖+‖Y.energyTrace‖+(‖V‖+p*‖Ξ‖) := by dsimp only [p]; ring
    _ ≤ C*‖L D‖+B*‖Q D'‖ := add_le_add hTrace hRateBound
    _ ≤ C*((2*I)*‖D‖)+B*(‖Q‖*(2*‖D‖)) :=
      add_le_add (mul_le_mul_of_nonneg_left hWBound hC) (mul_le_mul_of_nonneg_left hQBound hB)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
