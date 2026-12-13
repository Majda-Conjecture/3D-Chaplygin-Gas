import ChaplyginBlowup.AcousticFiniteRawSourceBudget
import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Pass from the differentiated raw pressure source to its physical
Sobolev norm. Both feedback products are taken on the predecessor
traces of the same coupled solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 19000000 in
theorem AcousticFinitePressureSpatialData.raw_Sobolev_le_of_original_source
    {T κ a R D : ℝ} (hT : 0 < T) (hD : 0 ≤ D) {n m : ℕ} (hm : m ≤ n)
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {B : Variables ℝ} {P : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ H B P)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hc : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo n J) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let U₂ (l : List Space) := traceToLp hT.le (U l)
    let W₂ (l : List Space) := traceToLp hT.le (W l)
    let V (l : List Space) := acousticVectorInsert.compLpL 2 τ (U₂ l)
    let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U₂ [] t x = u (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (Y.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) ((W₂ [] t x).fst,(W₂ [] t x).snd)) →
    ∀ (M N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace)),
    (∀ l e, l.length < n → ∀ t : I, ∀ {u v : EnergySpace},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M l t u) (M l t v+M (e::l) t u)) →
    (∀ l e, l.length < n → ∀ t : I, ∀ {u v : EnergySpace},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (N l t u) (N l t v+N (e::l) t u)) →
    (∀ t z, (M [] t z : Space → AcousticFibre) =ᵐ[volume] fun x => K t x (z x)) →
    (∀ t z, (N [] t z : Space → AcousticFibre) =ᵐ[volume] fun x => Q t x (z x)) →
    ∀ {D₁ D₂ : ℝ}, 0 ≤ D₁ → 0 ≤ D₂ →
    (∀ t, ‖M [] t‖ ≤ D₁) → (∀ t, ‖N [] t‖ ≤ D₂) →
    (∀ k ≤ m, ∀ α : Fin k → Fin 3, let l := (List.ofFn α).map axis
      ∃ gᵥ gₚ : TimeL2 T ℝ,
        (∀ᵐ t ∂τ, let r := projIcc 0 T hT.le t
          ‖spatialWeakCommutator (fun j => M j r)
            (fun e => V e t) l‖ ≤ ‖gᵥ t‖) ∧
        (∀ᵐ t ∂τ, let r := projIcc 0 T hT.le t
          ‖spatialWeakCommutator (fun j => N j r)
            (fun e => W₂ e t) l‖ ≤ ‖gₚ t‖) ∧ ‖gᵥ‖+‖gₚ‖ ≤ D) →
    labelTimeSobolevNorm Y.raw m ≤ (2:ℝ)^m*(‖acousticVectorL2‖*
      (weightedInverseSourceSobolevNorm J m+
        (D₁*‖acousticVectorInsert‖+D₂)*(Real.sqrt T*‖coupledSobolevTraceSize m U W‖)+D)) := by
  intro τ I U₂ W₂ V K Q hu hJBase hRaw M N hM hN hMR hNR D₁ D₂ hD₁ hD₂ hCap₁ hCap₂ hComm
  have hU₂ := predecessor_traceToLp_spatialWord_bound hT.le U hU
  have hW₂ := predecessor_traceToLp_spatialWord_bound hT.le W hW
  have hV : HasTimeL2SpatialWeakDerivativesTo n V := hU₂.1.map acousticVectorInsert
    (fun _ _ _ h => IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) h
      (energyPairMap.comp (inr ℝ ℝ Space)))
  have hBase := Y.raw_base_eq_finite_feedback (a := a) (R := R) hT hc U₂ W₂ J hu hJBase hRaw M N hMR hNR
  have hWord := Y.norm_raw_word_le_of_finite_feedback hT.le V W₂ J hV hW₂.1 hJ
    M N hM hN hBase hD₁ hD₂ hCap₁ hCap₂
  have hSource := weightedInverseSourceSobolevNorm_nonneg J m
  have hUW := norms_le_coupledSobolevTraceSize m U W
  apply labelTimeSobolevNorm_le_of_wordMaximum Y.raw m (by positivity)
  intro k hk
  apply Finset.sup'_le
  intro α _
  let l := (List.ofFn α).map axis
  have hLen : l.length ≤ n := by
    simpa only [l,List.length_map,List.length_ofFn] using hk.trans hm
  obtain ⟨gᵥ,gₚ,hgᵥ,hgₚ,hg⟩ := hComm k hk α
  have hUWord := (hU₂.2 m hm).2 (List.ofFn α) (by simpa only [List.length_ofFn] using hk)
  have hWWord := (hW₂.2 m hm).2 (List.ofFn α) (by simpa only [List.length_ofFn] using hk)
  let A := Real.sqrt T*‖coupledSobolevTraceSize m U W‖
  have hLeft : ‖V l‖ ≤ ‖acousticVectorInsert‖*A := calc
    _ ≤ ‖acousticVectorInsert‖*‖U₂ l‖ :=
      (acousticVectorInsert.compLpL 2 τ).le_of_opNorm_le acousticVectorInsert.norm_compLpL_le _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hUWord.trans (mul_le_mul_of_nonneg_left hUW.1 (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hRight : ‖W₂ l‖ ≤ A :=
    hWWord.trans (mul_le_mul_of_nonneg_left hUW.2 (Real.sqrt_nonneg _))
  have hJWord := norm_coordinateWord_le_weightedInverseSourceSobolevNorm J hk α
  refine (hWord l hLen gᵥ gₚ hgᵥ hgₚ).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    _ = ‖J l‖+(D₁*‖V l‖+D₂*‖W₂ l‖)+(‖gᵥ‖+‖gₚ‖) := by ring
    _ ≤ weightedInverseSourceSobolevNorm J m+
        (D₁*(‖acousticVectorInsert‖*A)+D₂*A)+D :=
      add_le_add (add_le_add hJWord (add_le_add (mul_le_mul_of_nonneg_left hLeft hD₁)
        (mul_le_mul_of_nonneg_left hRight hD₂))) hg
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
