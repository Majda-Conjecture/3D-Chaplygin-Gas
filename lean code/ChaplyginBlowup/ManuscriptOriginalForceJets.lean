import ChaplyginBlowup.ManuscriptAngularForceInput
import ChaplyginBlowup.AcousticExternalForceSobolev
import ChaplyginBlowup.OriginalWeightedSourceMembership

/-! The original forcing is one weighted spacetime L² class. Its four
Fourier components at a single prescribed order supply the weak source
array and the angular-frequency norms at every preceding order. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The actual time-L² coordinate of a joint physical force, before Fourier transformation. -/
def physicalForceComponent {T : ℝ} (D : SlabEnergy T) (i : Option (Fin 3)) :
    TimeL2 T Sobolev.SpatialL2 :=
  ((physicalForceCoordinate i).compLpL 2 (volume : Measure Space)).compLpL 2 (timeMeasure T)
    (productL2Slices (μ := timeMeasure T) (ν := (volume : Measure Space)) D)

private theorem physicalForceComponent_ae {T : ℝ} (D : SlabEnergy T) (i : Option (Fin 3)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      physicalForceComponent D i t x = physicalForceCoordinate i (D (t,x)) := by
  let V := productL2Slices (μ := timeMeasure T) (ν := (volume : Measure Space)) D
  let A := (physicalForceCoordinate i).compLpL 2 (volume : Measure Space)
  filter_upwards [productL2Slices_ae D,A.coeFn_compLpL V] with t hV hA
  have ht : physicalForceComponent D i t = A (V t) := hA
  rw [ht]
  filter_upwards [(physicalForceCoordinate i).coeFn_compLpL (V t),hV] with x ha hv
  exact ha.trans (congrArg (physicalForceCoordinate i) hv)

/-- Angular Fourier representatives of the same time-dependent physical
coordinate agree in the time-space L² class. -/
theorem angular_time_force_eq {T s : ℝ} {F G H : TimeL2 T Sobolev.SpatialL2}
    (hG : ∀ᵐ t ∂timeMeasure T, Sobolev.IsAngularWeightedTransform s 1 (F t) (G t))
    (hH : ∀ᵐ t ∂timeMeasure T, Sobolev.IsAngularWeightedTransform s 1 (F t) (H t)) : G = H := by
  apply Lp.ext
  filter_upwards [hG,hH] with t hg hh
  exact Lp.ext (Filter.EventuallyEq.trans hg (Filter.EventuallyEq.symm hh))

/-- Read the angular Fourier norm at one order directly on the original
weighted force, using any weak derivative array with that zero-order class. -/
theorem exists_angular_norm_of_original_force {T : ℝ} (j : ℕ) (D : SlabEnergy T)
    (src : List Space → TimeL2 T EnergySpace) (hOrder : HasTimeL2SpatialWeakDerivativesTo j src)
    (hBase : src [] = productL2Slices (μ := timeMeasure T) (ν := (volume : Measure Space)) D) :
    ∃ H : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2,
      (∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsAngularWeightedTransform j 1
        (physicalForceComponent D i t) (H i t)) ∧
      Real.sqrt (∑ i, ‖H i‖^2) = Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src j := by
  let V := productL2Slices (μ := timeMeasure T) (ν := (volume : Measure Space)) D
  obtain ⟨H,hH,hNorm⟩ := exists_weightedInverseSourceSobolevNorm_angular j src
    hOrder
  refine ⟨H,?_,hNorm⟩
  intro i
  let L := (physicalForceCoordinate i).compLpL 2 (volume : Measure Space)
  filter_upwards [hH i,L.coeFn_compLpL V] with t ht hcomp
  have heq : physicalForceComponent D i t = L (V t) := hcomp
  change src [] = V at hBase
  rw [heq,← hBase]
  exact ht

set_option maxHeartbeats 5200000 in
/-- The source array has the same joint zero-order representative as the original
force. At every lower order its norm is the Fourier norm of that force. -/
theorem exists_manuscriptSourceJets_of_original_force {T a R : ℝ} (m : ℕ)
    (D : SlabEnergy T) (f : SpaceTime → ℝ) (F : SpaceTime → Space)
    (hD : (D : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => energyPairMap (conjugatingWeight a R z.2*f z,conjugatingWeight a R z.2 • F z))
    (G : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2)
    (hG : ∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsAngularWeightedTransform m 1
      (physicalForceComponent D i t) (G i t)) :
    ∃ src : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo m src ∧
      src [] = productL2Slices (μ := timeMeasure T) (ν := (volume : Measure Space)) D ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
        energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) ∧
      ∀ j ≤ m, ∃ H : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2,
        (∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsAngularWeightedTransform j 1
          (physicalForceComponent D i t) (H i t)) ∧
        Real.sqrt (∑ i, ‖H i‖^2) = Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src j := by
  let inv := Sobolev.angularFrequencyEquiv.symm.toContinuousLinearMap
  let Gnorm (i : Option (Fin 3)) := inv.compLpL 2 (timeMeasure T) (G i)
  have hNorm (i : Option (Fin 3)) : ∀ᵐ t ∂timeMeasure T, Sobolev.IsWeightedTransform m
      (physicalForceComponent D i t) (Gnorm i t) := by
    filter_upwards [hG i,inv.coeFn_compLpL (G i)] with t ht he
    change Gnorm i t = Sobolev.angularFrequencyEquiv.symm (G i t) at he
    rw [he]
    exact ht.isWeightedTransform
  have hPhys := Measure.ae_ae_eq_curry_of_prod hD
  have hs : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), physicalForceComponent D none t x =
      ((conjugatingWeight a R x*f (t,x) : ℝ):ℂ) := by
    filter_upwards [physicalForceComponent_ae D none,hPhys] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx hy
    exact hx.trans (congrArg (physicalForceCoordinate none) hy)
  have hv (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      physicalForceComponent D (some i) t x = (((conjugatingWeight a R x • F (t,x)) i : ℝ):ℂ) := by
    filter_upwards [physicalForceComponent_ae D (some i),hPhys] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx hy
    exact hx.trans (congrArg (physicalForceCoordinate (some i)) hy)
  obtain ⟨src,hOrder,hRep,_⟩ := exists_originalWeightedForce_spatialJets m f F
    (physicalForceComponent D none) (Gnorm none) (fun i => physicalForceComponent D (some i))
    (fun i => Gnorm (some i)) (hNorm none) (fun i => hNorm (some i)) hs hv
  let V := productL2Slices (μ := timeMeasure T) (ν := (volume : Measure Space)) D
  have hBase : src [] = V := by
    apply Lp.ext
    filter_upwards [hRep,productL2Slices_ae D,hPhys] with t ht hV hD'
    apply Lp.ext
    filter_upwards [ht,hV,hD'] with x hx hy hz
    exact hx.trans (hz.symm.trans hy.symm)
  refine ⟨src,hOrder,hBase,hRep,?_⟩
  intro j hj
  exact exists_angular_norm_of_original_force j D src
    (fun l e hl => hOrder l e (hl.trans_le hj)) hBase

end ChaplyginBlowup.Acoustic
