import ChaplyginBlowup.AcousticFiniteResponseStability
import ChaplyginBlowup.FiniteSpatialCoordinateJets

/-! The complete space of coherent finite acoustic traces, with the
supremum over its coordinate words and over the closed time interval. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Finite coordinate words with their actual spatial weak derivative relations. -/
abbrev FiniteAcousticTraceSpace (T : ℝ) (m : ℕ) :=
  {Y : AcousticCoordinateWord m → Trace T EnergySpace // AcousticCoordinateWord.HasTraceDerivatives Y}

private theorem isClosed_finiteAcousticTraceSpace (T : ℝ) (m : ℕ) :
    IsClosed {Y : AcousticCoordinateWord m → Trace T EnergySpace |
      AcousticCoordinateWord.HasTraceDerivatives Y} := by
  let E := AcousticCoordinateWord m → Trace T EnergySpace
  let ev (α : AcousticCoordinateWord m) (t : Icc (0:ℝ) T) (Y : E) := Y α t
  have hEv (α : AcousticCoordinateWord m) (t : Icc (0:ℝ) T) : Continuous (ev α t) :=
    (ContinuousMap.evalCLM ℝ t).continuous.comp (continuous_apply α)
  let S (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3)
      (t : Icc (0:ℝ) T) (φ : SpatialTest AcousticFibre) :=
    {Y : E | ⟪ev (AcousticCoordinateWord.ofList (i::w) (Nat.succ_le_of_lt hw)) t Y,spatialTestL2 φ⟫ =
      -⟪ev (AcousticCoordinateWord.ofList w hw.le) t Y,
        spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) φ)⟫}
  have hEq : {Y : E | AcousticCoordinateWord.HasTraceDerivatives Y} = ⋂ w, ⋂ hw, ⋂ i, ⋂ t, ⋂ φ, S w hw i t φ := by
    ext Y
    simp only [mem_ofPred_eq,mem_iInter]
    rfl
  rw [hEq]
  exact isClosed_iInter fun w => isClosed_iInter fun hw => isClosed_iInter fun i =>
    isClosed_iInter fun t => isClosed_iInter fun φ =>
      isClosed_eq ((hEv _ t).inner continuous_const) (((hEv _ t).inner continuous_const).neg)

instance instCompleteSpaceFiniteAcousticTraceSpace (T : ℝ) (m : ℕ) : CompleteSpace (FiniteAcousticTraceSpace T m) :=
  (isClosed_finiteAcousticTraceSpace T m).completeSpace_coe

instance instNonemptyFiniteAcousticTraceSpace (T : ℝ) (m : ℕ) : Nonempty (FiniteAcousticTraceSpace T m) := by
  refine ⟨⟨fun _ => 0,?_⟩⟩
  intro w hw i t
  change IsSpatialWeakDerivative (axis i) (0 : EnergySpace) 0
  intro φ
  simp

/-- Evaluate every actual spatial direction from the same finite coordinate family. -/
def FiniteAcousticTraceSpace.spatialJet {T : ℝ} {m : ℕ} (Y : FiniteAcousticTraceSpace T m)
    (l : List Space) : Trace T EnergySpace :=
  coordinateJetEvaluation l (fun w : List (Fin 3) =>
    if hw : w.length ≤ m then Y.1 (AcousticCoordinateWord.ofList w hw) else 0)

theorem FiniteAcousticTraceSpace.spatialJet_map_axis {T : ℝ} {m : ℕ} (Y : FiniteAcousticTraceSpace T m)
    (w : List (Fin 3)) (hw : w.length ≤ m) :
    Y.spatialJet (w.map axis) = Y.1 (AcousticCoordinateWord.ofList w hw) := by
  rw [spatialJet,coordinateJetEvaluation_map_axis,dif_pos hw]

theorem FiniteAcousticTraceSpace.hasSpatialWeakDerivatives_spatialJet {T : ℝ} {m : ℕ}
    (Y : FiniteAcousticTraceSpace T m) (t : Icc (0:ℝ) T) :
    HasSpatialWeakDerivativesTo m (fun l => Y.spatialJet l t) := by
  intro l e hl
  let F (w : List (Fin 3)) := if hw : w.length ≤ m then Y.1 (AcousticCoordinateWord.ofList w hw) else 0
  have hF (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3) :
      IsSpatialWeakDerivative (axis i) (F w t) (F (i::w) t) := by
    have hwi : (i::w).length ≤ m := Nat.succ_le_of_lt hw
    simpa only [F,dif_pos hw.le,dif_pos hwi] using Y.2 w hw i t
  change IsSpatialWeakDerivative e (coordinateJetEvaluation l F t) (coordinateJetEvaluation (e::l) F t)
  rw [coordinateJetEvaluation_trace_apply,coordinateJetEvaluation_trace_apply]
  exact coordinateJetEvaluation_finiteWeakDerivative (fun w => F w t) hF l hl e

end ChaplyginBlowup.Acoustic
