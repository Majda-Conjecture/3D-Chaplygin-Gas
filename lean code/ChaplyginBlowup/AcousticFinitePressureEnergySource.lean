import ChaplyginBlowup.AcousticFinitePressureOrderedSource
import ChaplyginBlowup.AcousticPressureMultiplierContinuity
import ChaplyginBlowup.SlabWeightedSource

/-! Read the actual differentiated pressure equation in the form used
by the acoustic estimate, retaining its original density commutator. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private theorem pressureFeedback_memLp_of_closed_coefficients {T a R : ℝ} (hT : 0 ≤ T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hQ : HasContinuousBoundedSpatialDerivativesTo 0
      (fun (t : Icc (0:ℝ) T) x => weightedKineticPressureFeedback a R c v (t,x))) :
    MemLp (fun z : SpaceTime => weightedKineticPressureFeedback a R c v (projIcc 0 T hT z.1,z.2))
      ∞ ((timeMeasure T).prod (volume : Measure Space)) := by
  obtain ⟨G,hG,hRep⟩ := hQ [] le_rfl
  let p := projIcc 0 T hT
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have hEval : Continuous (fun z : (Space →ᵇ (AcousticFibre →L[ℝ] AcousticFibre)) × Space => z.1 z.2) :=
    continuous_eval
  have hPath : Continuous (fun z : SpaceTime => G (p z.1) (z.2)) :=
    hEval.comp (((hG.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd)
  have hForm (z : SpaceTime) : G (p z.1) z.2 = weightedKineticPressureFeedback a R c v (p z.1,z.2) :=
    hRep _ _
  refine memLp_top_of_bound (hPath.congr hForm).aestronglyMeasurable C (Eventually.of_forall fun z => ?_)
  rw [← hForm z]
  exact ((G (p z.1)).norm_coe_le_norm z.2).trans (hC _ (mem_univ _))

set_option maxHeartbeats 24500000 in
/-- The original ordered mass source has exactly the radial and weight
terms consumed by the acoustic estimate. Subtracting them leaves a joint
L² source, with the actual raw derivative and density commutator. -/
theorem AcousticFinitePressureSpatialData.exists_orderedMassSource_for_energy
    {T a R κ : ℝ} (hT : 0 ≤ T) {m : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (fun x => (c (z.1,x))⁻¹)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T}
    (D : AcousticFinitePressureSpatialData T m κ (fun t x => (c (t,x))⁻¹) hρ A S F)
    (hPos : ∀ᵐ z ∂labelSlabMeasure T, (c z)⁻¹ ≠ 0)
    (hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => ((c (z.1,x))⁻¹)⁻¹) z.2)
      ∞ (labelSlabMeasure T))
    (hQ : HasContinuousBoundedSpatialDerivativesTo 0
      (fun (t : Icc (0:ℝ) T) x => weightedKineticPressureFeedback a R c v (t,x)))
    (l : List Space) (hl : l.length ≤ m) (V : Variables ℝ)
    (hV : MemLp V.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space))) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let K := extendTime (Ioo (0:ℝ) T) (fun z => -(velocitySkew v z) (V.q z))
    let L (z : SpaceTime) := conjugatingPressureSource (c z) (V.p z) (v z) (V.q z) (conjugatingLogGradient a R z.2)
    let C := spatialWeakCommutator (piolaSlabMultiplierTo m A) (fun j => D.raw j-D.gradient j) l
    let E := (slabSpatialSlices T).symm
    ∃ (J : SlabFields T) (Z : SpaceTime → Space),
      IsMassSource τ (fun t x => (c (t,x))⁻¹) (J : SpaceTime → Space) (D.potential l) ∧
      MemLp Z 2 μ ∧ (J : SpaceTime → Space) =ᵐ[μ] K+L+Z ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
        Z (t,x) = E (D.raw l) t x+c (t,x) • E C t x-(K (t,x)+L (t,x)) := by
  intro τ μ K L C E
  let Q (z : SpaceTime) := weightedKineticPressureFeedback a R c v (projIcc 0 T hT z.1,z.2)
  have hQp : MemLp Q ∞ μ := pressureFeedback_memLp_of_closed_coefficients hT hQ
  let B (z : SpaceTime) := Q z (V.kineticPair z)
  let U := boundedL2Multiplier hQp (hV.toLp V.kineticPair)
  have hB : MemLp B 2 μ := (Lp.memLp U).ae_eq (by
    filter_upwards [boundedL2Multiplier_ae hQp (hV.toLp V.kineticPair),hV.coeFn_toLp] with z hz hv
    rw [hz,hv])
  let b (z : SpaceTime) := (B z).snd
  have hb : MemLp b 2 μ := (WithLp.sndL 2 ℝ ℝ Space).comp_memLp' hB
  have hbEq : b =ᵐ[μ] K+L := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)] with z hz
    have hs : (projIcc 0 T hT z.1 : ℝ) = z.1 :=
      congrArg Subtype.val (projIcc_of_mem hT (Ioo_subset_Icc_self hz))
    change (weightedKineticPressureFeedback a R c v (projIcc 0 T hT z.1,z.2) (V.kineticPair z)).snd = _
    rw [hs,weightedKineticPressureFeedback_snd,weightedPressureOperator_apply]
    have hK : K z = -(velocitySkew v z) (V.q z) :=
      Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioo (0:ℝ) T from hz) _
    rw [Pi.add_apply,hK]
    rfl
  let J : SlabFields T := (spaceFirstSlabEquiv T).symm (D.raw l+spaceFirstSlabMultiplier hInv C)
  obtain ⟨hJ,hRep⟩ := D.orderedMassSource hPos l hl hInv
  let Z (z : SpaceTime) := J z-b z
  have hZ : MemLp Z 2 μ := (Lp.memLp J).sub hb
  refine ⟨J,Z,hJ,hZ,?_,?_⟩
  · filter_upwards [hbEq] with z hz
    change J z = (K+L) z+(J z-b z)
    rw [hz]
    abel
  · filter_upwards [hRep,Measure.ae_ae_of_ae_prod hbEq] with t ht hbT
    filter_upwards [ht,hbT] with x hx hy
    change J (t,x) = E (D.raw l) t x+((c (t,x))⁻¹)⁻¹ • E C t x at hx
    change J (t,x)-b (t,x) = _
    rw [hx,hy,inv_inv,Pi.add_apply]

end ChaplyginBlowup.Acoustic
