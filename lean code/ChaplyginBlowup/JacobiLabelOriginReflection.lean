import ChaplyginBlowup.JacobiLabelExistence
import ChaplyginBlowup.HomogeneousPotentialOriginReflection
import ChaplyginBlowup.TimeSobolevMap

/-! The spatial reflection acts on both components of the actual displacement
graph and preserves the original two endpoint conditions and Piola constraint. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

def jacobiSpatialReflection : SpatialL2 →L[ℝ] SpatialL2 :=
  (originReflectFields (Measure.measurePreserving_neg (volume : Measure Space))).toContinuousLinearMap

def jacobiTimeReflection (T : ℝ) : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2 :=
  jacobiSpatialReflection.compLpL 2 (timeMeasure T)

def jacobiGraphReflection (T : ℝ) : Graph T SpatialL2 →L[ℝ] Graph T SpatialL2 :=
  mapGraph T jacobiSpatialReflection

theorem jacobiTimeReflection_ae {T : ℝ} (u : TimeL2 T SpatialL2) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      jacobiTimeReflection T u t a = -u t (-a) := by
  filter_upwards [jacobiSpatialReflection.coeFn_compLpL u] with t ht
  change jacobiTimeReflection T u t = jacobiSpatialReflection (u t) at ht
  rw [ht]
  exact originReflectFields_ae (Measure.measurePreserving_neg volume) (u t)

theorem jacobiTimeReflection_involutive (T : ℝ) :
    Function.Involutive (jacobiTimeReflection T) := by
  intro u
  apply Lp.ext
  filter_upwards [jacobiTimeReflection_ae u,
    jacobiTimeReflection_ae (jacobiTimeReflection T u)] with t ht hu
  apply Lp.ext
  filter_upwards [hu,(Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae ht]
    with a ha hb
  rw [ha]
  change jacobiTimeReflection T u t (-a) = -u t (-(-a)) at hb
  rw [hb,neg_neg,neg_neg]

theorem jacobiGraphReflection_involutive (T : ℝ) :
    Function.Involutive (jacobiGraphReflection T) := by
  intro w
  apply WithLp.ofLp_injective 2
  exact Prod.ext (jacobiTimeReflection_involutive T w.fst) (jacobiTimeReflection_involutive T w.snd)

theorem IsJacobiLabelTest.originReflection {T : ℝ} {X : SpaceTime → Space}
    {w : Graph T SpatialL2} (hw : isJacobiLabelTest X w)
    (hX : ∀ᵐ t ∂timeMeasure T, ∀ a,
      inverseFlowJacobian X (t,-a) = inverseFlowJacobian X (t,a)) :
    isJacobiLabelTest X (jacobiGraphReflection T w) := by
  refine ⟨mapGraph_mem_H10 T jacobiSpatialReflection hw.1,?_⟩
  filter_upwards [hw.2,hX,jacobiTimeReflection_ae w.fst] with t hSol hA hu
  intro φ
  let ψ := originReflectScalarTest φ
  let f (a : Space) := ⟪inverseFlowJacobian X (t,a) (w.fst t a),gradient ψ a⟫
  have hf (a : Space) : gradient ψ (-a) = -gradient φ a := by
    change gradient (fun x => φ (-x)) (-a) = _
    rw [gradient_comp_originReflection _ φ.contDiff,neg_neg]
  have hPair : (fun a => ⟪inverseFlowJacobian X (t,a)
      ((jacobiGraphReflection T w).fst t a),gradient φ a⟫) =ᵐ[volume] fun a => f (-a) := by
    filter_upwards [hu] with a ha
    change jacobiTimeReflection T w.fst t a = -w.fst t (-a) at ha
    change ⟪inverseFlowJacobian X (t,a) (jacobiTimeReflection T w.fst t a),gradient φ a⟫ =
      ⟪inverseFlowJacobian X (t,-a) (w.fst t (-a)),gradient ψ (-a)⟫
    rw [ha,← hA a,map_neg,hf,inner_neg_left,inner_neg_right]
  have hVol := Measure.measurePreserving_neg (volume : Measure Space)
  have hEmbedding := (Homeomorph.neg Space).toMeasurableEquiv.measurableEmbedding
  exact (integral_congr_ae hPair).trans ((hVol.integral_comp hEmbedding f).trans (hSol ψ))

end ChaplyginBlowup.Acoustic
