import ChaplyginBlowup.AcousticFeedbackCommutatorWord
import ChaplyginBlowup.AcousticFiniteMixedTimeProduct
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.WeightedPhysicalSobolevTrace

/-! Exact ordered products of the physical feedback on a fixed finite
trace. The logarithmic weight and the L² perturbation use their own
finite weak product rules. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxHeartbeats 20000000 in
/-- Construct the actual L² forcing of a finite acoustic or velocity
trace. The coefficient perturbation has square-integrable derivatives
through `m`; only its zeroth spatial multiplier must be bounded. -/
theorem exists_finiteFeedback_timeJets_with_commutator
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 ≤ T) (hR : 0 < R) {m : ℕ} (hm : 5 ≤ m)
    (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
    (Q : Icc (0:ℝ) T → Space → AcousticFibre →L[ℝ] AcousticFibre)
    (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (hQJ : HasContinuousBoundedSpatialDerivativesTo 0 Q)
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    let L := conjugatingLogGradient a R
    let Q₀ := M ∘ L
    ∀ {B : ℝ}, 0 < B →
    (∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)), w.length ≤ m →
      let d := orderedDerivative (w.map axis) (fun x => hilbertOperatorEntries basis (Q t x-Q₀ x))
      MemLp d 2 (volume : Measure Space) ∧ lpNorm d 2 volume ≤ B) →
    ∃ V : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = Q (projIcc 0 T hT t) x (traceToLp hT (U []) t x)) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT t
        let l := w.map axis
        ∀ᵐ x ∂(volume : Measure Space), V l t x = Q s x (U l s x)+
          acousticFeedbackCommutatorWord (Q s) (fun j => U j s) w x := by
  intro L Q₀ B hB hCoeff
  let I := Icc (0:ℝ) T
  let τ := timeMeasure T
  let Q₁ (t : I) (x : Space) := Q t x-Q₀ x
  have hL : ContDiff ℝ ∞ L := conjugatingLogGradient_contDiff a hR
  have hQ₀ : ContDiff ℝ ∞ Q₀ := M.contDiff.comp hL
  have hQ₁ (t : I) : ContDiff ℝ ∞ (Q₁ t) := (hQ t).sub hQ₀
  obtain ⟨d,hd,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hLJ : HasContinuousBoundedSpatialDerivativesTo (T := T) m (fun _ => L) :=
    of_timeIndependent L hL (fun l _ => ⟨d l,hd l⟩)
  have hQ₀J : HasContinuousBoundedSpatialDerivativesTo (T := T) m (fun _ => Q₀) :=
    hLJ.map M (fun _ => hL)
  have hQ₀J' : HasContinuousBoundedSpatialDerivativesTo (T := T) 0 (fun _ => Q₀) :=
    fun l hl => hQ₀J l (hl.trans (Nat.zero_le m))
  have hQ₁J : HasContinuousBoundedSpatialDerivativesTo 0 Q₁ :=
    hQJ.sub hQ₀J' hQ (fun _ => hQ₀)
  obtain ⟨P,hP,hRule⟩ := exists_finite_spatialMultiplierTrace (fun (_ : I) => Q₀) (fun _ => hQ₀) hQ₀J
  obtain ⟨Z,hZ,hZ₀,hZrep⟩ := exists_trace_spatialJets_of_multiplierTrace (fun (_ : I) => Q₀) P hP hRule U hU
  let Z₀ (l : List Space) := traceToLp hT (Z l)
  have hZ₀d : HasTimeL2SpatialWeakDerivativesTo m Z₀ := by
    intro l e hl
    filter_upwards [traceToLp_ae hT (Z l),traceToLp_ae hT (Z (e::l))] with t ht he
    change Z₀ l t = Z l (projIcc 0 T hT t) at ht
    change Z₀ (e::l) t = Z (e::l) (projIcc 0 T hT t) at he
    rw [ht,he]
    exact hZ (projIcc 0 T hT t) l e hl
  obtain ⟨J,hJ,_⟩ := exists_finite_spatialMultiplierTrace Q₁ hQ₁ hQ₁J
  obtain ⟨_,_,hMixed⟩ := exists_timeL2_acousticMixedMatrixProduct_with_reps basis
  have hUcap (w : List (Fin 3)) (hw : w.length ≤ m) : ‖U (w.map axis)‖ ≤ spatialWordNormSum U m := by
    simpa only [List.ofFn_get] using norm_coordinateWord_le_spatialWordNormSum U hw w.get
  obtain ⟨Z₁,hZ₁,hBase,hWords,_⟩ := hMixed hT hm Q₁ hQ₁ (J []) (hJ [] le_rfl) hB hCoeff U hU
    (spatialWordNormSum_nonneg U m) hUcap
  refine ⟨Z₀+Z₁,hZ₀d.add hZ₁,?_,?_⟩
  · filter_upwards [Lp.coeFn_add (Z₀ []) (Z₁ []),traceToLp_ae hT (Z []),
      traceToLp_ae hT (U []),hBase] with t ht hz hu h₁
    let s := projIcc 0 T hT t
    change (Z₀ []+Z₁ []) t = Z₀ [] t+Z₁ [] t at ht
    change Z₀ [] t = Z [] s at hz
    change traceToLp hT (U []) t = U [] s at hu
    change ∀ᵐ x ∂(volume : Measure Space), (Z₀ []+Z₁ []) t x = _
    rw [ht,hz,hu]
    rw [hu] at h₁
    filter_upwards [Lp.coeFn_add (Z [] s) (Z₁ [] t),hZ₀ s,h₁] with x hAdd h₀ h₁x
    change (Z [] s+Z₁ [] t) x = Z [] s x+Z₁ [] t x at hAdd
    rw [hAdd,h₀,h₁x]
    change Q₀ x (U [] s x)+(Q s x-Q₀ x) (U [] s x) = Q s x (U [] s x)
    rw [sub_apply]
    abel
  · intro w hw
    let l := w.map axis
    filter_upwards [Lp.coeFn_add (Z₀ l) (Z₁ l),traceToLp_ae hT (Z l),hWords w hw]
      with t ht hZt h₁
    let s := projIcc 0 T hT t
    let W (j : List Space) := U j s
    let C₀ := spatialWeakCommutator (fun j => P j s) W l
    have h₀ : Z₀ l t = P [] s (W l)+C₀ := by
      change Z₀ l t = Z l s at hZt
      rw [hZt,hZrep s l]
      exact spatialWeakOrderedProduct_eq (fun j => P j s) W l
    have hC₀ : (C₀ : Space → AcousticFibre) =ᵐ[volume] acousticFeedbackCommutatorWord Q₀ W w :=
      acousticFeedbackCommutatorWord_ae_of_multiplier Q₀ (fun j => P j s) W w
        (fun j hj => hP j (hj.trans hw) s)
    have hProd : matrixProductWord (Q₁ s) W w = (fun x => Q₁ s x (W l x))+
        acousticFeedbackCommutatorWord (Q₁ s) W w :=
      sum_derivativePartitions_principalTerm w
        (fun j k x => orderedDerivative (j.map axis) (Q₁ s) x (W (k.map axis) x))
    have hJoin : acousticFeedbackCommutatorWord (Q s) W w =
        acousticFeedbackCommutatorWord (Q₁ s) W w+acousticFeedbackCommutatorWord Q₀ W w := by
      have he : Q₁ s+Q₀ = Q s := sub_add_cancel _ _
      rw [← he]
      exact acousticFeedbackCommutatorWord_add (hQ₁ s) hQ₀ W w
    change (Z₀ l+Z₁ l) t = Z₀ l t+Z₁ l t at ht
    change ∀ᵐ x ∂(volume : Measure Space), (Z₀ l+Z₁ l) t x = _
    rw [ht,h₀]
    filter_upwards [Lp.coeFn_add (P [] s (W l)+C₀) (Z₁ l t),Lp.coeFn_add (P [] s (W l)) C₀,
      hP [] (Nat.zero_le m) s (W l),hC₀,h₁] with x hSum hSum₀ hPar hCom hVar
    change (P [] s (W l)+C₀+Z₁ l t) x = (P [] s (W l)+C₀) x+Z₁ l t x at hSum
    change (P [] s (W l)+C₀) x = P [] s (W l) x+C₀ x at hSum₀
    change Z₁ l t x = matrixProductWord (Q₁ s) W w x at hVar
    rw [hSum,hSum₀,hPar,hCom,hVar,hProd,hJoin]
    change Q₀ x (W l x)+acousticFeedbackCommutatorWord Q₀ W w x+
      ((Q s x-Q₀ x) (W l x)+acousticFeedbackCommutatorWord (Q₁ s) W w x) = _
    rw [sub_apply]
    simp only [Pi.add_apply]
    abel

end ChaplyginBlowup.Acoustic
