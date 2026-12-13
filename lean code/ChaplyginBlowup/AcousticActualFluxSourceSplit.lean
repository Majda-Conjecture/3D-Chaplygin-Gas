import ChaplyginBlowup.AcousticActualFluxSourcesClosedSlab
import ChaplyginBlowup.AcousticMollifiedPhysicalFields

/-! The physical flux error in the weak source identity is exactly the
same Bochner commutator whose ordinary cost tends to zero. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

private theorem spatialConvolution_map (κ : ScalarTest)
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace E] [CompleteSpace H] (L : E →L[ℝ] H)
    {U : Space → E} (hU : LocallyIntegrable U volume) (x : Space) :
    L (spatialConvolution κ U x) = spatialConvolution κ (fun y => L (U y)) x := by
  have hI : Integrable (fun y => κ (x-y) • U y) volume :=
    κ.hasCompactSupport.convolutionExists_right (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
      hU κ.contDiff.continuous x
  change L (∫ y, κ (x-y) • U y) = ∫ y, κ (x-y) • L (U y)
  rw [← L.integral_comp_comm hI]
  exact integral_congr_ae (Eventually.of_forall fun y => L.map_smul _ _)

local notation "Fibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 1800000 in
/-- The two separate pressure and potential flux differences are the two
projections of the actual spatial commutator, on each integrable slice. -/
theorem physicalSpatialFluxError_eq_split (n : ℕ) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (U : Variables ℝ) (t : ℝ)
    (hU : LocallyIntegrable (fun x => U.kineticPair (t,x)) volume)
    (hA : LocallyIntegrable (fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (U.kineticPair (t,x))) volume) :
    let κ := spatialSmoothingTest n
    let p := spatialConvolution κ (fun x => U.p (t,x))
    let q := spatialConvolution κ (fun x => U.q (t,x))
    let A (x : Space) := vectorFlux (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))
    let B (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))
    (fun x => (physicalSpatialFluxError n c v U (t,x)).fst) =
      spatialConvolution κ B - (fun x => scalarFlux (c (t,x)) (v (t,x)) (q x) (p x)) ∧
    (fun x => (physicalSpatialFluxError n c v U (t,x)).snd) =
      spatialConvolution κ A - (fun x => vectorFlux (c (t,x)) (v (t,x)) (q x) (p x)) := by
  intro κ p q A B
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let Y (x : Space) := acousticFluxPairMap (c (t,x)) (v (t,x)) (U.kineticPair (t,x))
  let Uδ (x : Space) := spatialConvolution κ (fun y => U.kineticPair (t,y)) x
  have hP (x : Space) : P (Uδ x) = p x := spatialConvolution_map κ P hU x
  have hQ (x : Space) : Q (Uδ x) = q x := spatialConvolution_map κ Q hU x
  have hUδ (x : Space) : Uδ x = energyPairMap (p x,q x) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).injective (Prod.ext (hP x) (hQ x))
  have hB (x : Space) : P (spatialConvolution κ Y x) = spatialConvolution κ B x :=
    spatialConvolution_map κ P hA x
  have hV (x : Space) : Q (spatialConvolution κ Y x) = spatialConvolution κ A x :=
    spatialConvolution_map κ Q hA x
  constructor
  · funext x
    change P (spatialConvolution κ Y x - acousticFluxPairMap (c (t,x)) (v (t,x)) (Uδ x)) = _
    rw [map_sub,hB,hUδ,acousticFluxPairMap_apply]
    rfl
  · funext x
    change Q (spatialConvolution κ Y x - acousticFluxPairMap (c (t,x)) (v (t,x)) (Uδ x)) = _
    rw [map_sub,hV,hUδ,acousticFluxPairMap_apply]
    rfl

end ChaplyginBlowup.Acoustic
