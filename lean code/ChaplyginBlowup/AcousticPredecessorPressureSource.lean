import ChaplyginBlowup.AcousticPressureRawBudget
import ChaplyginBlowup.AcousticExogenousWordBudget
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.SpatialWordTimeControl

/-! The raw pressure source contains the original forcing and two
    feedback products of the same coupled solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 3500000 in
theorem predecessor_traceToLp_spatialWord_bound {T : ℝ} (hT : 0 ≤ T) {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    let V (l : List Space) := traceToLp hT (U l)
    HasTimeL2SpatialWeakDerivativesTo n V ∧
    ∀ j ≤ n,
      ‖timeSpatialWordControl V j‖ ≤ (3:ℝ)^(j+1)*(Real.sqrt T*‖spatialSobolevTraceSize U j‖) ∧
      ∀ I : List (Fin 3), I.length ≤ j → ‖V (I.map axis)‖ ≤ Real.sqrt T*‖spatialSobolevTraceSize U j‖ := by
  intro V
  have hW : HasTimeL2SpatialWeakDerivativesTo n V := by
    intro l e hl
    filter_upwards [traceToLp_ae hT (U l),traceToLp_ae hT (U (e::l))] with t h₀ h₁
    change IsSpatialWeakDerivative e (traceToLp hT (U l) t) (traceToLp hT (U (e::l)) t)
    rw [h₀,h₁]
    exact hU (projIcc 0 T hT t) l e hl
  let L : Trace T (HilbertSpatialL2 E) →L[ℝ] TimeL2 T (HilbertSpatialL2 E) := traceToLp hT
  have hOp : ‖L‖ ≤ Real.sqrt T := by
    unfold L traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  refine ⟨hW,?_⟩
  intro j _
  have hPoint (I : List (Fin 3)) (hI : I.length ≤ j) :
      ‖V (I.map axis)‖ ≤ Real.sqrt T*‖spatialSobolevTraceSize U j‖ := by
    have hSob := norm_coordinate_traceWord_le_sobolevTraceSize U hI I.get
    rw [List.ofFn_get] at hSob
    change ‖L (U (I.map axis))‖ ≤ _
    exact (L.le_of_opNorm_le hOp (U (I.map axis))).trans
      (mul_le_mul_of_nonneg_left hSob (Real.sqrt_nonneg _))
  exact ⟨norm_timeSpatialWordControl_le_of_wordNorm V j (by positivity) (fun k hk I =>
    hPoint (List.ofFn I) (by simpa only [List.length_ofFn] using hk)),hPoint⟩

set_option maxHeartbeats 16500000 in
theorem AcousticPressureSpatialData.norm_raw_word_le_of_original_source
    {T κ a R : ℝ} (hT : 0 < T) {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {B : Variables ℝ} {P : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H B P)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hc : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (W J : List Space → TimeL2 T EnergySpace)
    (hW : HasTimeL2SpatialWeakDerivativesTo n W) (hJ : HasTimeL2SpatialWeakDerivativesTo n J) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    let V (l : List Space) := acousticVectorInsert.compLpL 2 τ (U l)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U [] t x = u (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (Y.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) ((W [] t x).fst,(W [] t x).snd)) →
    ∀ (hK : ∀ t, ContDiff ℝ ∞ (K t)) (s : List Space → ℝ)
      (hs : ∀ t l x, ‖orderedDerivative l (K t) x‖ ≤ s l),
    (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hK t) s (hs t) l)) →
    ∀ (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (d : List Space → ℝ)
      (hd : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ d l),
    (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hQ t) d (hd t) l)) →
    ∀ l : List Space, l.length ≤ n → ∀ gᵥ gₚ : TimeL2 T ℝ,
    (∀ᵐ t ∂τ, let r := projIcc 0 T hT.le t
      ‖spatialWeakCommutator (spatialOrderedMultiplier (hK r) s (hs r))
        (fun j => V j t) l‖ ≤ ‖gᵥ t‖) →
    (∀ᵐ t ∂τ, let r := projIcc 0 T hT.le t
      ‖spatialWeakCommutator (spatialOrderedMultiplier (hQ r) d (hd r))
        (fun j => W j t) l‖ ≤ ‖gₚ t‖) →
    ‖Y.raw l‖ ≤ ‖acousticVectorL2‖*(‖J l‖+s []*‖V l‖+‖gᵥ‖+d []*‖W l‖+‖gₚ‖) := by
  intro τ I K Q V hu hF hRaw hK s hs hContK hQ d hd hContQ
  obtain ⟨X,hX,hXBase,hXBound⟩ :=
    exists_weightedAcousticExogenous_jets_with_wordBound (a := a) (R := R)
      hT n hc U hU hu J hJ hF hK s hs hContK
  have hPressureBase : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = weightedPressureBase a R v u F γ (t,x) :=
    hXBase.mono fun _ ht => ht.mono fun _ hx => congrArg (fun y : AcousticFibre => y.snd) hx
  intro l hl gᵥ gₚ hVComm hPComm
  have hU' := hXBound l hl gᵥ hVComm
  have hW' := Y.norm_raw_word_le (a := a) (R := R) hT X W hX hW hPressureBase
    hRaw hQ d hd hContQ l hl gₚ hPComm
  exact hW'.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hU' le_rfl) le_rfl) (norm_nonneg _))

end ChaplyginBlowup.Acoustic
