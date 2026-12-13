import ChaplyginBlowup.AcousticFiniteScalarCoefficients
import ChaplyginBlowup.AcousticFiniteScalarGamma

/-! Separate the same-order scalar source from the exact two coefficient
commutators of the original mass equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem weightedKineticScalarFeedback_eq_weight_add_gamma
    (a R : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) :
    weightedKineticScalarFeedback a R c γ v z =
      weightedKineticScalarFeedback a R c 0 v z+scalarGammaFeedbackMap (γ z) := by
  apply ContinuousLinearMap.ext
  intro w
  change energyPairMap (weightedScalarOperator a R c γ v z (w.fst,w.snd),0) =
    energyPairMap (weightedScalarOperator a R c 0 v z (w.fst,w.snd),0)+scalarGammaFeedbackMap (γ z) w
  rw [scalarGammaFeedbackMap_apply,← map_add]
  apply congrArg energyPairMap
  apply Prod.ext
  · simp only [Prod.mk_add_mk,weightedScalarOperator_apply,Pi.zero_apply,mul_zero,zero_mul,zero_add]
    abel
  · simp

set_option maxHeartbeats 11600000 in
/-- The full same-order term is the original scalar operator. Every summand
in either remainder has at least one derivative on its coefficient. -/
theorem weightedScalar_orderedFeedback_split {T a R : ℝ}
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} (t : Icc (0:ℝ) T)
    (N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (hN : ∀ y : EnergySpace, (N [] t y : Space → AcousticFibre) =ᵐ[volume] fun x =>
      weightedKineticScalarFeedback a R c 0 v (t,x) (y x))
    (U : List Space → Trace T EnergySpace) (w : List (Fin 3)) :
    let l := w.map axis
    let V (j : List Space) := U j t
    let B (j : List Space) := N j t
    let A (x : Space) := scalarGammaFeedbackMap (γ (t,x))
    let K := orderedJetProduct B V l
    let C := spatialWeakCommutator B V l
    let D := ((commutatorPartitions w).map fun p x =>
      orderedDerivative (p.1.map axis) A x (V (p.2.map axis) x)).sum
    ∀ᵐ x ∂(volume : Measure Space),
      (K x).fst+(matrixProductWord A V w x).fst =
        weightedScalarOperator a R c γ v (t,x) ((V l x).fst,(V l x).snd)+(C x).fst+(D x).fst := by
  intro l V B A K C D
  have hK : K = B [] (V l)+C := spatialWeakOrderedProduct_eq B V l
  have hD : matrixProductWord A V w = (fun x => A x (V l x))+D :=
    sum_derivativePartitions_principalTerm w
      (fun j k x => orderedDerivative (j.map axis) A x (V (k.map axis) x))
  rw [hK,hD]
  filter_upwards [Lp.coeFn_add (B [] (V l)) C,hN (V l)] with x hx hN'
  change (B [] (V l)+C) x = B [] (V l) x+C x at hx
  change B [] (V l) x = weightedKineticScalarFeedback a R c 0 v (t,x) (V l x) at hN'
  rw [hx,hN']
  change (weightedKineticScalarFeedback a R c 0 v (t,x) (V l x)).fst+(C x).fst+
      ((A x (V l x)).fst+(D x).fst) = _
  have hA : (A x (V l x)).fst = 2*γ (t,x)*(V l x).fst := by
    simp only [A,scalarGammaFeedbackMap_apply]
    rfl
  rw [hA,weightedKineticScalarFeedback_fst]
  simp only [weightedScalarOperator_apply,Pi.zero_apply,mul_zero,zero_mul,zero_add]
  abel

end ChaplyginBlowup.Acoustic
