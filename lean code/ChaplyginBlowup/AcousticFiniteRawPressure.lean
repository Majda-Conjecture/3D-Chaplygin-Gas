import ChaplyginBlowup.AcousticFiniteSlabSolution
import ChaplyginBlowup.SlabSpatialWeakDerivative

/-! Finite spatial derivatives of the actual raw vector forcing of the
constructed acoustic solution, before the physical mass projection. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
/-- Differentiate the original raw feedback of this finite acoustic field,
then add the same external forcing. Extracting the vector part preserves
all ordered weak derivatives. -/
private theorem FiniteAcousticSlabSolution.exists_rawPressureSpatialJets_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (X : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hMode : 5 ≤ m ∨ ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t)) :
    ∃ A : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m A ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        A [] t x = rawSymmetricAcousticFeedback a R c v (0+t,x)
          (traceToLp hT.le (X.spatialTrace []) t x)) ∧
      let H (l : List Space) := slabSpatialSlices T
        (acousticVectorL2.compLpL 2 (timeMeasure T) ((X.rawExternal+A) l))
      HasSpatialWeakDerivativesTo m H := by
  classical
  obtain ⟨C,_,hConstruct⟩ := hMode.elim
    (fun h => exists_acousticFinite_rawFeedback_onSubintervals (a := a) basis hR h hc hv G hG hG₀)
    (fun h => exists_acousticFinite_fixedRawFeedback_onSubintervals (a := a) hR m hc hv G h hG₀)
  let M := ∑ w : AcousticCoordinateWord m, ‖X.spatialTrace w.directions‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBound (w : List (Fin 3)) (hw : w.length ≤ m) : ‖X.spatialTrace (w.map axis)‖ ≤ M := by
    rw [← AcousticCoordinateWord.directions_ofList w hw]
    exact Finset.single_le_sum (f := fun w : AcousticCoordinateWord m => ‖X.spatialTrace w.directions‖)
      (fun _ _ => norm_nonneg _) (mem_univ (AcousticCoordinateWord.ofList w hw))
  obtain ⟨A,hA,hBase,_⟩ := hConstruct 0 T le_rfl hT (by rw [zero_add]) X.spatialTrace X.spatialDerivatives hM hBound
  let V (l : List Space) := acousticVectorL2.compLpL 2 (timeMeasure T) ((X.rawExternal+A) l)
  have hV : HasTimeL2SpatialWeakDerivativesTo m V := (X.rawExternal_derivatives.add hA).map acousticVectorL2
    (fun _ _ _ h => h.compLpL (WithLp.sndL 2 ℝ ℝ Space))
  refine ⟨A,hA,hBase,?_⟩
  change HasSpatialWeakDerivativesTo m (fun l => slabSpatialSlices T (V l))
  intro l e hl
  exact isSpatialWeakDerivative_slabSpatialSlices (hV l e hl)

set_option maxHeartbeats 12000000 in
/-- Differentiate the original raw feedback of this finite acoustic field,
then add the same external forcing. Extracting the vector part preserves
all ordered weak derivatives. -/
theorem FiniteAcousticSlabSolution.exists_rawPressureSpatialJets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (X : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ A : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m A ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        A [] t x = rawSymmetricAcousticFeedback a R c v (0+t,x)
          (traceToLp hT.le (X.spatialTrace []) t x)) ∧
      let H (l : List Space) := slabSpatialSlices T
        (acousticVectorL2.compLpL 2 (timeMeasure T) ((X.rawExternal+A) l))
      HasSpatialWeakDerivativesTo m H := by
  exact FiniteAcousticSlabSolution.exists_rawPressureSpatialJets_aux basis hT hR (by omega) X hc hv G hG hG₀ (Or.inl hm)

set_option maxHeartbeats 12000000 in
/-- Differentiate the original raw feedback of this finite acoustic field,
then add the same external forcing. Extracting the vector part preserves
all ordered weak derivatives. -/
theorem FiniteAcousticSlabSolution.exists_fixedRawPressureSpatialJets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (X : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ A : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m A ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        A [] t x = rawSymmetricAcousticFeedback a R c v (0+t,x)
          (traceToLp hT.le (X.spatialTrace []) t x)) ∧
      let H (l : List Space) := slabSpatialSlices T
        (acousticVectorL2.compLpL 2 (timeMeasure T) ((X.rawExternal+A) l))
      HasSpatialWeakDerivativesTo m H := by
  exact FiniteAcousticSlabSolution.exists_rawPressureSpatialJets_aux basis hT hR hm X hc hv G (fun t l e hl => hG t l e (hl.trans_le (Nat.le_succ _))) hG₀ (Or.inr hG)

end ChaplyginBlowup.Acoustic
