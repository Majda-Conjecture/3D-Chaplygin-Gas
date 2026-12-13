import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticFiniteMassProjectionIdentification
import ChaplyginBlowup.SpatialWeakTranslationOperator
import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! Apply the actual mass projection only to the vector part of a symmetric
acoustic source, with its differentiated density equation for the vector jets. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

/-- The zeroth source consists of the scalar raw term and the actual
mass-projected vector term. -/
def acousticProjectedSource {T : ℝ} (Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2) :
    TimeL2 T EnergySpace →L[ℝ] TimeL2 T EnergySpace :=
  (acousticScalarInsert.compLpL 2 (timeMeasure T)).comp (acousticScalarL2.compLpL 2 (timeMeasure T))+
    (acousticVectorInsert.compLpL 2 (timeMeasure T)).comp
      (Q.comp (acousticVectorL2.compLpL 2 (timeMeasure T)))

/-- The norm of the finite scalar identity and the finite vector projection. -/
def acousticProjectedSourceWordFactor (C : ℝ) : ℝ :=
  ‖acousticScalarInsert‖*‖acousticScalarL2‖+‖acousticVectorInsert‖*C*‖acousticVectorL2‖

theorem acousticProjectedSourceWordFactor_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ acousticProjectedSourceWordFactor C := by
  unfold acousticProjectedSourceWordFactor
  positivity

set_option maxHeartbeats 16500000 in
/-- For the actual projected source, finite spatial regularity uses the
projector's own differentiated density equations. -/
theorem HasFiniteMassGradientProjectionControl.exists_projectedSource_jets {T κ C : ℝ} {m : ℕ}
    {ρ : ℝ → Space → ℝ}
    {hD : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2}
    (hProjection : HasFiniteMassGradientProjectionControl m κ hD Q C)
    (F : List Space → TimeL2 T EnergySpace) (hF : HasTimeL2SpatialWeakDerivativesTo m F)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ M) :
    ∃ U : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo m U ∧
      U [] = acousticProjectedSource Q (F []) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ‖U (w.map axis)‖ ≤ acousticProjectedSourceWordFactor C*M := by
  let τ := timeMeasure T
  let A := acousticScalarL2
  let B := acousticVectorL2
  let i := acousticScalarInsert
  let j := acousticVectorInsert
  let s (l : List Space) := A.compLpL 2 τ (F l)
  let q (l : List Space) := B.compLpL 2 τ (F l)
  have hs : HasTimeL2SpatialWeakDerivativesTo m s := hF.map A (fun _ _ _ h =>
    IsSpatialWeakDerivative.compLpL h (WithLp.fstL 2 ℝ ℝ Space))
  have hq : HasTimeL2SpatialWeakDerivativesTo m q := hF.map B (fun _ _ _ h =>
    IsSpatialWeakDerivative.compLpL h (WithLp.sndL 2 ℝ ℝ Space))
  have hqb (w : List (Fin 3)) (hw : w.length ≤ m) : ‖q (w.map axis)‖ ≤ ‖B‖*M :=
    ((B.compLpL 2 τ).le_of_opNorm_le B.norm_compLpL_le _).trans
      (mul_le_mul_of_nonneg_left (hB w hw) (norm_nonneg _))
  obtain ⟨V,hV₀,hV,hVB⟩ := hProjection.exists_timeL2_jets q hq
  let d (l : List Space) := i.compLpL 2 τ (s l)
  let e (l : List Space) := j.compLpL 2 τ (V l)
  have hd : HasTimeL2SpatialWeakDerivativesTo m d := hs.map i (fun _ _ _ h =>
    IsSpatialWeakDerivative.compLpL h (energyPairMap.comp (inl ℝ ℝ Space)))
  have he : HasTimeL2SpatialWeakDerivativesTo m e := hV.map j (fun _ _ _ h =>
    IsSpatialWeakDerivative.compLpL h (energyPairMap.comp (inr ℝ ℝ Space)))
  refine ⟨d+e,hd.add he,?_,?_⟩
  · simp only [Pi.add_apply,d,e,hV₀,s,q,acousticProjectedSource,add_apply,comp_apply,A,B,i,j,τ]
  · intro w hw
    let l := w.map axis
    have hSb : ‖s l‖ ≤ ‖A‖*M :=
      ((A.compLpL 2 τ).le_of_opNorm_le A.norm_compLpL_le _).trans
        (mul_le_mul_of_nonneg_left (hB w hw) (norm_nonneg _))
    have hDb : ‖d l‖ ≤ ‖i‖*(‖A‖*M) :=
      ((i.compLpL 2 τ).le_of_opNorm_le i.norm_compLpL_le _).trans (mul_le_mul_of_nonneg_left hSb (norm_nonneg _))
    have hEb : ‖e l‖ ≤ ‖j‖*(C*(‖B‖*M)) :=
      ((j.compLpL 2 τ).le_of_opNorm_le j.norm_compLpL_le _).trans
        (mul_le_mul_of_nonneg_left (hVB (mul_nonneg (norm_nonneg _) hM) hqb w hw) (norm_nonneg _))
    exact ((norm_add_le _ _).trans (add_le_add hDb hEb)).trans_eq
      (by dsimp only [A,B,i,j,acousticProjectedSourceWordFactor]; ring)

end ChaplyginBlowup.Acoustic
