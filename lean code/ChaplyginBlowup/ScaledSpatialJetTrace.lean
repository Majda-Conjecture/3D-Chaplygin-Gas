import ChaplyginBlowup.ScaledSpatialJetInclusion
import ChaplyginBlowup.TimeSobolevTrace

/-! Continuous traces of the actual spatial weak derivatives give a
continuous path in the scaled spatial Sobolev graph. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Sobolev

open TimeSobolev
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Store the same spatial trajectories with the exact Sobolev
normalization, simultaneously at all times of the closed slab. -/
def scaledSpatialJetTraceOfWeakWords {T freq : ℝ} (hf : 0 < freq) {m : ℕ}
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun w => U w t)) :
    Trace T (scaledSpatialJetGraph (K := K) freq m) := by
  refine ⟨fun t => scaledSpatialJetGraph_of_weakWords hf (fun w => U w t) (hU t),?_⟩
  let F (t : Icc (0:ℝ) T) (w : SpatialJetIndex m) :=
    spatialJetNormFactor freq m w • U ((List.ofFn w.2).map axis) t
  have hF : Continuous F := by
    apply continuous_pi
    intro w
    let M := (spatialJetNormFactor freq m w) • (ContinuousLinearMap.id ℝ (HilbertSpatialL2 K))
    exact M.continuous.comp (U ((List.ofFn w.2).map axis)).continuous
  have hPi : Continuous (fun t => WithLp.toLp 2 (F t)) := (PiLp.continuous_toLp 2 _).comp hF
  exact hPi.subtype_mk _

theorem spatialJetRead_scaledSpatialJetTraceOfWeakWords {T freq : ℝ} (hf : 0 < freq) {m : ℕ}
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (t : Icc (0:ℝ) T) (w : SpatialJetIndex m) :
    spatialJetRead freq m w ((scaledSpatialJetTraceOfWeakWords hf U hU) t).1 =
      U ((List.ofFn w.2).map axis) t :=
  spatialJetRead_scaledSpatialJetGraph_of_weakWords hf _ (hU t) w

theorem norm_sq_scaledSpatialJetTraceOfWeakWords {T freq : ℝ} (hf : 0 < freq) {m : ℕ}
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun w => U w t)) (t : Icc (0:ℝ) T) :
    ‖scaledSpatialJetTraceOfWeakWords hf U hU t‖^2 =
      ∑ w : SpatialJetIndex m, angularFourierFactor^2*(m.choose w.1.val:ℝ)*
        (freq⁻¹^w.1.val)^2*‖U ((List.ofFn w.2).map axis) t‖^2 :=
  norm_sq_scaledSpatialJetGraph_of_weakWords hf _ (hU t)

end ChaplyginBlowup.Sobolev
