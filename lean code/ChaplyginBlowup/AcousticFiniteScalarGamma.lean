import ChaplyginBlowup.AcousticFiniteMixedTimeProduct
import ChaplyginBlowup.AcousticFiniteMultiplierTrace
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.WeightedPhysicalSobolevTrace

/-! The `2γp` term uses the actual finite mixed product, with no
extra bounded derivative of `γ` at the highest order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

/-- The scalar output of the mass-residual part of the feedback. -/
def scalarGammaFeedbackMap : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  ((2:ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight
    ((energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space))

theorem scalarGammaFeedbackMap_apply (γ : ℝ) (w : AcousticFibre) :
    scalarGammaFeedbackMap γ w = energyPairMap (2*γ*w.fst,0) := by
  change (2*γ) • energyPairMap (w.fst,0) = _
  rw [← map_smul]
  apply congrArg energyPairMap
  ext <;> simp [smul_eq_mul]

set_option maxHeartbeats 12500000 in
/-- Supply the original scalar residual feedback and all its ordered
products. The top spatial derivative of `γ` is used in L². -/
theorem exists_weightedScalarGamma_timeJets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : 5 ≤ m)
    {γ : SpaceTime → ℝ}
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x)))
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo m (fun l => Γ l t))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    ∃ D : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m D ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        D [] t x = scalarGammaFeedbackMap (γ (projIcc 0 T hT t,x)) (traceToLp hT (U []) t x)) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT t
        (D (w.map axis) t : Space → AcousticFibre) =ᵐ[volume]
          matrixProductWord (fun x => scalarGammaFeedbackMap (γ (s,x))) (fun l => U l s) w := by
  let I := Icc (0:ℝ) T
  let A (t : I) (x : Space) := scalarGammaFeedbackMap (γ (t,x))
  let H := (hilbertOperatorEntries basis).comp scalarGammaFeedbackMap
  have hA (t : I) : ContDiff ℝ ∞ (A t) := scalarGammaFeedbackMap.contDiff.comp (hγ t)
  have hΓ₂ (t : I) : HasSpatialWeakDerivativesTo (0+2) (fun l => Γ l t) :=
    fun l e hl => hΓ t l e (by omega)
  have hA₀ : HasContinuousBoundedSpatialDerivativesTo 0 A :=
    (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Γ _ hγ hΓ₂ hΓ₀).map
      scalarGammaFeedbackMap hγ
  obtain ⟨L,hL,_⟩ := exists_finite_spatialMultiplierTrace A hA hA₀
  have hRep (t : I) (l : List Space) (hl : l.length ≤ m) :
      (Γ l t : Space → ℝ) =ᵐ[volume] orderedDerivative l (fun x => γ (t,x)) := by
    induction l with
    | nil => exact hΓ₀ t
    | cons e l ih =>
      have hlen : l.length < m := Nat.lt_of_succ_le hl
      have hD := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hγ t).contDiffOn)
      exact (hΓ t l e hlen).ae_eq_fderiv_of_contDiff hD (ih hlen.le)
  let B := 1+‖H‖*spatialWordNormSum Γ m
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (norm_nonneg _) (spatialWordNormSum_nonneg Γ m))
  have hCoeff (t : I) (w : List (Fin 3)) (hw : w.length ≤ m) :
      let a := orderedDerivative (w.map axis) (hilbertOperatorEntries basis ∘ A t)
      MemLp a 2 (volume : Measure Space) ∧ lpNorm a 2 volume ≤ B := by
    intro a
    let l := w.map axis
    have hl : l.length ≤ m := by simpa only [l,List.length_map] using hw
    have hMem := (Lp.memLp (Γ l t)).ae_eq (hRep t l hl)
    have hBound : ‖Γ l‖ ≤ spatialWordNormSum Γ m := by
      simpa only [l,List.ofFn_get] using norm_coordinateWord_le_spatialWordNormSum Γ hw w.get
    have hNorm : lpNorm (orderedDerivative l (fun x => γ (t,x))) 2 volume ≤ spatialWordNormSum Γ m := by
      have h := ((Γ l).norm_coe_le_norm t).trans hBound
      rwa [Lp.norm_def,eLpNorm_congr_ae (hRep t l hl),toReal_eLpNorm hMem.1] at h
    change MemLp (orderedDerivative l (H ∘ fun x => γ (t,x))) 2 volume ∧
      lpNorm (orderedDerivative l (H ∘ fun x => γ (t,x))) 2 volume ≤ B
    have h := orderedDerivative_linearLp H (hγ t) l hMem
    exact ⟨h.1,h.2.trans ((mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one))⟩
  obtain ⟨_,_,hMixed⟩ := exists_timeL2_acousticMixedMatrixProduct_with_reps basis
  have hCap (w : List (Fin 3)) (hw : w.length ≤ m) : ‖U (w.map axis)‖ ≤ spatialWordNormSum U m := by
    simpa only [List.ofFn_get] using norm_coordinateWord_le_spatialWordNormSum U hw w.get
  obtain ⟨D,hD,hD₀,hDrep,_⟩ := hMixed hT hm A hA (L []) (hL [] le_rfl) hB hCoeff U hU
    (spatialWordNormSum_nonneg U m) hCap
  exact ⟨D,hD,hD₀,hDrep⟩

set_option maxHeartbeats 12500000 in
/-- Construct the actual scalar residual product at a fixed order and
retain its Leibniz terms. The background needs two additional spatial
derivatives for the bounded coefficient norms. -/
theorem exists_weightedScalarGamma_fixedTimeJets
    {T : ℝ} (hT : 0 ≤ T) (m : ℕ) {γ : SpaceTime → ℝ}
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x)))
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    ∃ D : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m D ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        D [] t x = scalarGammaFeedbackMap (γ (projIcc 0 T hT t,x)) (traceToLp hT (U []) t x)) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT t
        (D (w.map axis) t : Space → AcousticFibre) =ᵐ[volume]
          matrixProductWord (fun x => scalarGammaFeedbackMap (γ (s,x))) (fun l => U l s) w := by
  classical
  let I := Icc (0:ℝ) T
  let A (t : I) (x : Space) := scalarGammaFeedbackMap (γ (t,x))
  have hA (t : I) : ContDiff ℝ ∞ (A t) := scalarGammaFeedbackMap.contDiff.comp (hγ t)
  have hAj : HasContinuousBoundedSpatialDerivativesTo m A :=
    (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Γ _ hγ hΓ hΓ₀).map
      scalarGammaFeedbackMap hγ
  let W (l : List Space) := traceToLp hT (U l)
  have hW : HasTimeL2SpatialWeakDerivativesTo m W := by
    intro l e hl
    filter_upwards [traceToLp_ae hT (U l),traceToLp_ae hT (U (e::l))] with t ht he
    change W l t = U l (projIcc 0 T hT t) at ht
    change W (e::l) t = U (e::l) (projIcc 0 T hT t) at he
    rw [ht,he]
    exact hU (projIcc 0 T hT t) l e hl
  obtain ⟨M,D,hRep,hD,hD₀,hSlice⟩ :=
    exists_timeL2_spatialJets_of_finiteMultiplier_with_slices hT m A hA hAj W hW
  refine ⟨D,hD,hD₀,?_⟩
  intro w hw
  have hwm : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw
  let P := (derivativePartitions w).toFinset
  have hWrep : ∀ᵐ t ∂timeMeasure T, ∀ p ∈ P,
      W (p.2.map axis) t = U (p.2.map axis) (projIcc 0 T hT t) :=
    P.eventually_all.mpr fun p _ => traceToLp_ae hT (U (p.2.map axis))
  filter_upwards [hSlice (w.map axis) hwm,hWrep] with t hDt hWt
  let s := projIcc 0 T hT t
  change D (w.map axis) t = orderedJetProduct (fun l => M l s) (fun l => W l t) (w.map axis) at hDt
  change (D (w.map axis) t : Space → AcousticFibre) =ᵐ[volume]
    matrixProductWord (A s) (fun l => U l s) w
  rw [hDt]
  simp only [matrixProductWord,orderedJetProduct,derivativePartitions_map,List.map_map]
  apply spatialL2_coe_listSum
  intro p hp
  have hpLen := derivativePartitions_length hp
  have hlen : (p.1.map axis).length ≤ m := by simp only [List.length_map]; omega
  change (M (p.1.map axis) s (W (p.2.map axis) t) : Space → AcousticFibre) =ᵐ[volume]
    fun x => orderedDerivative (p.1.map axis) (A s) x (U (p.2.map axis) s x)
  rw [hWt p (List.mem_toFinset.mpr hp)]
  exact hRep _ hlen s (U (p.2.map axis) s)

end ChaplyginBlowup.Acoustic
