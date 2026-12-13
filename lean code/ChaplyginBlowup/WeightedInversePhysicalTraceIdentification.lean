import ChaplyginBlowup.WeightedInverseSameSolutionOutput
import ChaplyginBlowup.CoupledPhysicalEnergy

/-! The Sobolev trace of the same solution consists of the original total
velocity and the original sound-speed variable, read from its energy trace. -/

noncomputable section
open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The high-order trace has the original weighted representatives. The
factor `c²` converts the scalar energy variable to the sound perturbation. -/
theorem PhysicalInverseSpatialReadout.totalSoundTrace_ae {T : ℝ} {hT : 0 < T}
    {X v JA : SpaceTime → Space} {ρ β c f : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β G} {Y : AcousticDriveSolution T hT c v f JA} {m : ℕ}
    (top : PhysicalInverseSpatialReadout J Y m) (Z W : Trace T EnergySpace)
    (hC : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (hTop : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space),
      Z t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x))
    (hW : (jointEnergyTrace hT.le W : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => energyPairMap (Y.state.p z,J.velocity z+Y.state.q z)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le Z (t,x) = energyPairMap
        (c (t,x)^2*(jointEnergyTrace hT.le W (t,x)).fst,(jointEnergyTrace hT.le W (t,x)).snd) := by
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  filter_upwards [hTime,jointEnergyTrace_ae hT.le Z,jointEnergyTrace_ae hT.le Y.energyTrace,
    top.velocity_ae,traceToLp_ae hT.le (top.velocity []),Measure.ae_ae_of_ae_prod hW,
    Measure.ae_ae_of_ae_prod Y.state_eq_jointEnergyTrace] with t ht hz hY hu hU hw hy
  let s : Icc (0:ℝ) T := ⟨t,ht⟩
  filter_upwards [hz,hY,hu,hw,hy,top.acoustic_rep s,hTop s] with x hz hY hu hw hy hr hs
  have hZ : jointEnergyTrace hT.le Z (t,x) = Z s x := by
    simpa only [traceExtension,projIcc_of_mem _ ht,s] using hz
  have hY' : jointEnergyTrace hT.le Y.energyTrace (t,x) = Y.energyTrace s x := by
    simpa only [traceExtension,projIcc_of_mem _ ht,s] using hY
  have hU' : top.velocity [] s x = J.velocity (t,x) := by
    rw [hU] at hu
    simpa only [traceExtension,projIcc_of_mem _ ht,s] using hu
  have hKin := hy.trans (hY'.trans hr)
  have hp := congrArg (fun a : AcousticFibre => a.fst) hKin
  have hq := congrArg (fun a : AcousticFibre => a.snd) hKin
  change Y.state.p (t,x) = (c (t,x)^2)⁻¹*(top.acoustic [] s x).fst at hp
  change Y.state.q (t,x) = (top.acoustic [] s x).snd at hq
  have hp' : c (t,x)^2*Y.state.p (t,x) = (top.acoustic [] s x).fst := by
    rw [hp,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (hC t ht x)),one_mul]
  rw [hZ,hs,hU',hw]
  let h := top.acoustic [] s x
  change energyPairMap (h.fst,h.snd)+energyPairMap (0,J.velocity (t,x)) = _
  rw [← map_add]
  change energyPairMap ((top.acoustic [] s x).fst+0,(top.acoustic [] s x).snd+J.velocity (t,x)) =
    energyPairMap (c (t,x)^2*Y.state.p (t,x),J.velocity (t,x)+Y.state.q (t,x))
  rw [hp',hq,add_zero,add_comm (J.velocity (t,x))]

end ChaplyginBlowup.Acoustic
