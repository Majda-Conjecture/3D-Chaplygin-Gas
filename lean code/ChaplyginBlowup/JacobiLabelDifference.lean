import ChaplyginBlowup.JacobiLabelExistence
import ChaplyginBlowup.NormalisedMaterialEquation

/-! Subtraction of solutions of the actual label-space Jacobi equation
on a common background. The same physical source norm measures the difference. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Helmholtz

private theorem jacobiOrdinaryLabelSource_eq {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (G : MassSlabL2 T ρ) (g : TimeL2 T SpatialL2)
    (hg : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g t a = pullNormalised X ρ G (t,a))
    (M : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2) (w : Graph T SpatialL2)
    (hM : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      M w.fst t a = massScaleLabelPath X ρ w.fst t a) :
    jacobiLabelSources X ρ G 0 w = -⟪g,M w.fst⟫ := by
  have hPair := labelPairing_eq_inner
    (show ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g t a = Real.sqrt (lagrangianMass X ρ (t,a)) • G (flowLift X (t,a)) from hg) hM
  simp only [jacobiLabelSources,hPair,Pi.zero_apply,smul_zero]
  simp [labelPairing]

private theorem clm_sub_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) : A (u-v) w = A u w-A v w := by
  exact (congrArg (fun B : E →L[ℝ] ℝ => B w) (A.map_sub u v)).trans
    (ContinuousLinearMap.sub_apply _ _ _)

private theorem neg_inner_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) : -⟪u,w⟫ - -⟪v,w⟫ = -⟪u-v,w⟫ := by
  rw [inner_sub_left]
  ring

set_option maxHeartbeats 6000000 in
theorem solvesJacobiLabel_sub {T : ℝ} {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (Q M K B C : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2)
    (hQ : ∀ z : TimeL2 T SpatialL2, Q z = 0 ↔
      ∀ᵐ t ∂timeMeasure T, ∀ φ : ScalarTest,
        (∫ a, ⟪inverseFlowJacobian X (t,a) (z t a),gradient φ a⟫) = 0)
    (hM : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      M u t a = massScaleLabelPath X ρ u t a)
    (hOp : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      K u t a = jacobiCurvature ρ v y (u t a) ∧
      B u t a = b y • u t a ∧ C u t a = b y • velocityJacobian v y (u t a))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ G : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L G t a = pullNormalised X ρ G (t,a))
    {G H : MassSlabL2 T ρ} {z y : Graph T SpatialL2}
    (hz : solvesJacobiLabel X v ρ b G 0 z) (hy : solvesJacobiLabel X v ρ b H 0 y) :
    solvesJacobiLabel X v ρ b ((G-H : MassSlabL2 T ρ) : SpaceTime → Space) 0 (z-y) := by
  let V : Submodule ℝ (Graph T SpatialL2) := constrainedH10 Q
  have hTest (w : Graph T SpatialL2) : w ∈ V ↔ isJacobiLabelTest X w :=
    (mem_constrainedH10 Q w).trans (and_congr Iff.rfl (hQ w.fst))
  let Z : V := ⟨z,(hTest z).2 hz.1⟩
  let Y : V := ⟨y,(hTest y).2 hy.1⟩
  refine ⟨(hTest (z-y)).1 (V.sub_mem Z.property Y.property),?_⟩
  intro w hw
  let W : V := ⟨w,(hTest w).2 hw⟩
  have hForm (U : V) := jacobiLabelForm_eq V M K B C hM hOp U W
  have hSource (F : MassSlabL2 T ρ) :
      jacobiLabelSources X ρ F 0 w = -⟪L F,M w.fst⟫ :=
    jacobiOrdinaryLabelSource_eq F (L F) (hL F) M w (hM w.fst)
  have hZ : jacobiForm V M K B C Z W = jacobiLabelSources X ρ G 0 w :=
    (hForm Z).symm.trans (hz.2 w hw)
  have hY : jacobiForm V M K B C Y W = jacobiLabelSources X ρ H 0 w :=
    (hForm Y).symm.trans (hy.2 w hw)
  calc
    jacobiLabelForm X v ρ b (z-y) w = jacobiForm V M K B C (Z-Y) W := hForm (Z-Y)
    _ = jacobiForm V M K B C Z W - jacobiForm V M K B C Y W :=
      clm_sub_eval (jacobiForm V M K B C) Z Y W
    _ = jacobiLabelSources X ρ G 0 w - jacobiLabelSources X ρ H 0 w :=
      congrArg₂ (fun a b : ℝ => a-b) hZ hY
    _ = -⟪L G,M w.fst⟫ - -⟪L H,M w.fst⟫ :=
      congrArg₂ (fun a b : ℝ => a-b) (hSource G) (hSource H)
    _ = -⟪L G-L H,M w.fst⟫ := neg_inner_sub _ _ _
    _ = -⟪L (G-H),M w.fst⟫ :=
      congrArg (fun a : TimeL2 T SpatialL2 => -⟪a,M w.fst⟫) (L.map_sub G H).symm
    _ = _ := (hSource (G-H)).symm

end ChaplyginBlowup.Acoustic
