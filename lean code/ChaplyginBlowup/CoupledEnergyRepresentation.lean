import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.AcousticPotentialVectorPairing
import ChaplyginBlowup.ProductL2Swap
import ChaplyginBlowup.AcousticWeakBalanceCongr

/-! Identify continuous physical energy traces with their unique joint
Lebesgue representatives on the slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace InnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

abbrev SlabEnergy (T : ℝ) := JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space)

def jointEnergyTrace {T : ℝ} (hT : 0 ≤ T) : Trace T EnergySpace →L[ℝ] SlabEnergy T :=
  productL2Slices.symm.toLinearIsometry.toContinuousLinearMap.comp (traceToLp hT)

set_option maxHeartbeats 5100000 in
theorem jointEnergyTrace_norm_le {T : ℝ} (hT : 0 ≤ T) :
    ‖jointEnergyTrace hT‖ ≤ Real.sqrt T := by
  have hTrace : ‖traceToLp (E := EnergySpace) hT‖ ≤ Real.sqrt T := by
    unfold traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro U
  change ‖productL2Slices.symm (traceToLp hT U)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (traceToLp hT).le_of_opNorm_le hTrace U

theorem jointEnergyTrace_ae {T : ℝ} (hT : 0 ≤ T) (U : Trace T EnergySpace) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT U (t,x) = traceExtension hT U t x := by
  let e := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
  let f := jointEnergyTrace hT U
  have hf := productL2Slices_ae f
  have he : e f = traceToLp hT U := e.apply_symm_apply _
  change ∀ᵐ t ∂timeMeasure T, (e f t : Space → AcousticFibre) =ᵐ[volume] fun x => f (t,x) at hf
  rw [he] at hf
  filter_upwards [hf,traceToLp_ae hT U] with t ht hq
  exact ht.symm.trans (EventuallyEq.of_eq
    (congrArg (fun w : EnergySpace => (w : Space → AcousticFibre)) hq))

theorem jointEnergyTrace_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (jointEnergyTrace hT.le) := by
  intro U V h
  apply traceToLp_injective_of_pos hT
  exact productL2Slices.symm.injective h

theorem eq_jointEnergyTrace_of_slices {T : ℝ} (hT : 0 ≤ T) {U : Trace T EnergySpace}
    {P : SpaceTime → AcousticFibre}
    (hP : AEStronglyMeasurable P ((timeMeasure T).prod (volume : Measure Space)))
    (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      P (t,x) = traceExtension hT U t x) :
    P =ᵐ[(timeMeasure T).prod (volume : Measure Space)] jointEnergyTrace hT U := by
  apply ae_eq_of_ae_ae_eq hP (Lp.aestronglyMeasurable (jointEnergyTrace hT U))
  filter_upwards [h,jointEnergyTrace_ae hT U] with t ht hu
  filter_upwards [ht,hu] with x hx hy
  exact hx.trans hy.symm

theorem IsWeakLinearMomentum.congr_slab {T : ℝ} {c p p' : SpaceTime → ℝ}
    {v F F' w w' : SpaceTime → Space}
    (h : IsWeakLinearMomentum T c v F w p)
    (hF : F =ᵐ[slabVolume T] F') (hw : w =ᵐ[slabVolume T] w')
    (hp : p =ᵐ[slabVolume T] p') :
    IsWeakLinearMomentum T c v F' w' p' := by
  intro φ
  have hL := integral_congr_ae (hw.mono fun z hz =>
    congrArg (fun y => ⟪y,transportTest v φ z⟫_ℝ) hz)
  have hR : (∫ z, ⟪velocityJacobian v z (w z)-F z,φ z⟫_ℝ +
        c z^3*p z*spatialDivergence φ z ∂slabVolume T) =
      ∫ z, ⟪velocityJacobian v z (w' z)-F' z,φ z⟫_ℝ +
        c z^3*p' z*spatialDivergence φ z ∂slabVolume T := by
    apply integral_congr_ae
    filter_upwards [hF,hw,hp] with z hf hz hq
    rw [hf,hz,hq]
  exact hL.symm.trans ((h φ).trans hR)

def IsWeakChaplyginPair (T : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (f : SpaceTime → ℝ) (F : SpaceTime → Space) (p : SpaceTime → ℝ) (w : SpaceTime → Space) : Prop :=
  WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (w z) (p z))
    (fun z => f z+2*(spatialDivergence v z-materialDerivative v c z/c z)*p z) ∧
  IsWeakLinearMomentum T c v F w p

theorem IsWeakChaplyginPair.congr_slab {T : ℝ} {c p p' f g : SpaceTime → ℝ}
    {v w w' F G : SpaceTime → Space} (h : IsWeakChaplyginPair T c v f F p w)
    (hf : f =ᵐ[(timeMeasure T).prod volume] g)
    (hF : F =ᵐ[(timeMeasure T).prod volume] G)
    (hp : p =ᵐ[(timeMeasure T).prod volume] p')
    (hw : w =ᵐ[(timeMeasure T).prod volume] w') :
    IsWeakChaplyginPair T c v g G p' w' := by
  have hFlux : (fun z => vectorFlux (c z) (v z) (w z) (p z)) =ᵐ[(timeMeasure T).prod volume]
      fun z => vectorFlux (c z) (v z) (w' z) (p' z) := by
    filter_upwards [hp,hw] with z h₁ h₂
    rw [h₁,h₂]
  have hSource : (fun z => f z+2*(spatialDivergence v z-materialDerivative v c z/c z)*p z)
      =ᵐ[(timeMeasure T).prod volume]
      fun z => g z+2*(spatialDivergence v z-materialDerivative v c z/c z)*p' z := by
    filter_upwards [hf,hp] with z h₁ h₂
    rw [h₁,h₂]
  refine ⟨h.1.congr_slab hp hFlux hSource,?_⟩
  rw [← slabVolume_eq_prod] at hF hp hw
  exact h.2.congr_slab hF hw hp

end ChaplyginBlowup.Acoustic
