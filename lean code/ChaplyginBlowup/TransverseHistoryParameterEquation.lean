import ChaplyginBlowup.TransverseForcedHistoryLinearSolve
import ChaplyginBlowup.FixedProjectionParameterDerivative

/-! Spatial and angular parameter derivatives of the selected historical
solution have zero time integral and satisfy the differentiated projected
equation with its actual Gram, skew and forcing terms. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 14000000 in
theorem exists_transverseHistory_parameterEquation
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {O : Set D} (hO : IsOpen O)
    (gram skew : D → TimeL2 T E →L[ℝ] TimeL2 T E) (F : D → TimeL2 T E)
    (hG : DifferentiableOn ℝ gram O) (hS : DifferentiableOn ℝ skew O)
    (hF : DifferentiableOn ℝ F O)
    (hCo : ∀ x ∈ O, ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le (gram x) (skew x) u,u⟫) :
    let A (x : D) := transverseHistoryOperator hT.le (gram x) (skew x)
    let I := timeBackwardIntegral (E := E) hT.le
    let J := totalTimeIntegral (E := E) hT.le
    ∃ w : D → TimeL2 T E,
      (∀ x ∈ O, J (w x) = 0 ∧ ∃ C : E, A x (w x)+I (F x) = timeConstant T C) ∧
      DifferentiableOn ℝ w O ∧
      ∀ x ∈ O, ∀ v : D,
        J (fderiv ℝ w x v) = 0 ∧
        κ*‖fderiv ℝ w x v‖ ≤ ‖(timeMeanZeroProjection hT.le)
          (((fderiv ℝ A x) v) (w x)+I (fderiv ℝ F x v))‖ ∧
        ∃ C : E, A x (fderiv ℝ w x v)+((fderiv ℝ A x) v) (w x)+
          I (fderiv ℝ F x v) = timeConstant T C := by
  intro A I J
  let V := J.ker
  let P := V.orthogonalProjectionOnto
  let C := fixedProjectionCompression V
  let B := C ∘ A
  let g (x : D) := -(I (F x))
  let M : (TimeL2 T E →L[ℝ] TimeL2 T E) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T E) :=
    (compL ℝ (TimeL2 T E) (TimeL2 T E) (TimeL2 T E)) I
  have hMD : Differentiable ℝ (fun N : TimeL2 T E →L[ℝ] TimeL2 T E => M N) := M.differentiable
  have hMS := Differentiable.comp_differentiableOn (𝕜 := ℝ) (f := skew)
    (g := fun N : TimeL2 T E →L[ℝ] TimeL2 T E => M N) hMD hS
  have hA : DifferentiableOn ℝ A O := by
    change DifferentiableOn ℝ (gram - ((fun N : TimeL2 T E →L[ℝ] TimeL2 T E => M N) ∘ skew)) O
    exact hG.sub hMS
  have hg : DifferentiableOn ℝ g O := (I.differentiable.comp_differentiableOn hF).neg
  have hCV (x : D) (hx : x ∈ O) (u : TimeL2 T E) (hu : u ∈ V) :
      κ*‖u‖^2 ≤ ⟪A x u,u⟫ := hCo x hx u (LinearMap.mem_ker.mp hu)
  obtain ⟨u,hEq,_,hDu⟩ := exists_fixedProjection_parameterDerivative V hO hκ A g hA hg hCV
  let w := V.subtypeL ∘ u
  have hConst (z : TimeL2 T E) (hz : V.starProjection z = 0) :
      ∃ c : E, z = timeConstant T c := by
    have hP := timeMeanZeroProjection_eq_starProjection (E := E) hT
    rw [← hP] at hz
    change z-timeConstant T (T⁻¹ • J z) = 0 at hz
    exact ⟨_,sub_eq_zero.mp hz⟩
  have hW (x : D) (hx : x ∈ O) : J (w x) = 0 ∧
      ∃ c : E, A x (w x)+I (F x) = timeConstant T c := by
    refine ⟨LinearMap.mem_ker.mp (u x).property,hConst _ ?_⟩
    have he := congrArg (fun z : V => (z : TimeL2 T E)) (hEq x hx)
    change V.starProjection (A x (w x)) = V.starProjection (-(I (F x))) at he
    rw [map_add,he,map_neg,neg_add_cancel]
  let d (x : D) : D →L[ℝ] V :=
    (Ring.inverse (B x)).comp (P.comp (fderiv ℝ g x)-((C.comp (fderiv ℝ A x)).flip (u x)))
  have hwD (x : D) (hx : x ∈ O) : HasFDerivAt w (V.subtypeL.comp (d x)) x :=
    V.subtypeL.hasFDerivAt.comp x (hDu x hx)
  refine ⟨w,hW,fun x hx => (hwD x hx).differentiableAt.differentiableWithinAt,?_⟩
  intro x hx v
  rw [(hwD x hx).fderiv]
  change J ((d x v : V) : TimeL2 T E) = 0 ∧
    κ*‖((d x v : V) : TimeL2 T E)‖ ≤ ‖(timeMeanZeroProjection hT.le)
      (((fderiv ℝ A x) v) (w x)+I (fderiv ℝ F x v))‖ ∧
    ∃ c : E, A x (d x v)+((fderiv ℝ A x) v) (w x)+I (fderiv ℝ F x v) = timeConstant T c
  have hUnit : IsUnit (B x) := (fixedProjectionCompression_isUnit_and_inverse_bound V
    (A x) hκ (hCV x hx)).1
  have hRight := Ring.mul_inverse_cancel (B x) hUnit
  have hR := congrArg (fun Q : V →L[ℝ] V =>
      Q (P (fderiv ℝ g x v)-C (fderiv ℝ A x v) (u x))) hRight
  change B x (d x v) = P (fderiv ℝ g x v)-C (fderiv ℝ A x v) (u x) at hR
  have hp := congrArg (fun z : V => (z : TimeL2 T E)) hR
  change V.starProjection (A x (d x v)) =
    V.starProjection (fderiv ℝ g x v)-V.starProjection ((fderiv ℝ A x v) (w x)) at hp
  have hgDer : fderiv ℝ g x = -(I.comp (fderiv ℝ F x)) :=
    ((I.hasFDerivAt.comp x ((hF x hx).differentiableAt (hO.mem_nhds hx)).hasFDerivAt).neg).fderiv
  rw [hgDer,neg_apply,comp_apply,map_neg] at hp
  change V.starProjection (A x (d x v)) =
    -V.starProjection (I (fderiv ℝ F x v))-V.starProjection ((fderiv ℝ A x v) (w x)) at hp
  let r := ((fderiv ℝ A x) v) (w x)+I (fderiv ℝ F x v)
  have hp' : V.starProjection (A x (d x v)) = V.starProjection (-r) := by
    change V.starProjection (A x (d x v)) =
      V.starProjection (-(((fderiv ℝ A x) v) (w x)+I (fderiv ℝ F x v)))
    rw [hp,map_neg,map_add]
    abel
  refine ⟨LinearMap.mem_ker.mp (d x v).property,?_,hConst _ ?_⟩
  · have h := fixedProjection_solution_bound V (A x) (hCV x hx) (d x v).property hp'
    rw [map_neg,norm_neg,← timeMeanZeroProjection_eq_starProjection hT] at h
    exact h
  · rw [map_add,map_add,hp]
    abel

end ChaplyginBlowup.Ray
