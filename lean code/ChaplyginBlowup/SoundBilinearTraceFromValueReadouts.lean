import ChaplyginBlowup.TimeTraceBilinearApplication
import ChaplyginBlowup.ConjugatingWeightReciprocalDerivatives
import ChaplyginBlowup.BoundedSpatialMultiplierTimeDerivative
import ChaplyginBlowup.ScaledSoundSymmetricQuadraticSource

/-! The ordered weighted product is bounded bilinear in its spatial
value and derivative readouts. Its trace has the exact physical formula. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private def scalarSoundMultiplier (a : Space →ᵇ ℝ) : EnergySpace →L[ℝ] EnergySpace :=
  boundedHilbertSpatialMultiplier
    ((toSpanSingleton ℝ (ContinuousLinearMap.id ℝ AcousticFibre)).compLeftContinuousBounded Space a)

private theorem scalarSoundMultiplier_ae (a : Space →ᵇ ℝ) (u : EnergySpace) :
    (scalarSoundMultiplier a u : Space → AcousticFibre) =ᵐ[volume] fun x => a x • u x := by
  let F := (toSpanSingleton ℝ (ContinuousLinearMap.id ℝ AcousticFibre)).compLeftContinuousBounded Space a
  filter_upwards [boundedHilbertSpatialMultiplier_ae F u] with x hx
  change boundedHilbertSpatialMultiplier F u x = _
  rw [hx]
  rfl

private def reciprocalWeightPath (a R : ℝ) (ha : 0 ≤ a) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (conjugatingWeight a R x)⁻¹)
    ((conjugatingWeight_contDiff a R).continuous.inv₀ fun x => (conjugatingWeight_pos a R x).ne')
    1 (norm_conjugatingWeight_reciprocal_le_one ha R)

private def logarithmicDerivativePath (a : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => conjugatingLogGradient a R x i)
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
      (conjugatingLogGradient_contDiff a hR).continuous)
    (|a| * (max 1 R⁻¹)*2)
    (fun x => (PiLp.norm_apply_le (conjugatingLogGradient a R x) i).trans (by
      simpa only [List.map_nil,orderedDerivative,zero_add,Nat.zero_add,one_pow,pow_one] using
        norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR (n := 0) [] (by simp) x))

private def weightedSoundBilinearComponent
    {T a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : X →L[ℝ] Trace T EnergySpace) (D : Fin 3 → X →L[ℝ] Trace T EnergySpace)
    (A : X →L[ℝ] Trace T (Space →ᵇ AcousticFibre)) (i : Fin 3) :
    X →L[ℝ] X →L[ℝ] Trace T EnergySpace :=
  let I := Icc (0:ℝ) T
  let M : X →L[ℝ] Trace T (EnergySpace →L[ℝ] EnergySpace) :=
    (((boundedHilbertSpatialMultiplier (K := AcousticFibre)).comp
      ((soundPrincipal (axis i)).compLeftContinuousBounded Space)).compLeftContinuous ℝ I).comp A
  let K : X →L[ℝ] Trace T EnergySpace :=
    ((scalarSoundMultiplier (reciprocalWeightPath a R ha)).compLeftContinuous ℝ I).comp
      (D i-((scalarSoundMultiplier (logarithmicDerivativePath a hR i)).compLeftContinuous ℝ I).comp Z)
  let L := traceClmApply (E := EnergySpace) (F := EnergySpace) T
  ((L.comp M).flip.comp K).flip

/-- The ordered weighted bilinear part of the physical sound residual. -/
def weightedSoundBilinearFromReadouts
    {T a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : X →L[ℝ] Trace T EnergySpace) (D : Fin 3 → X →L[ℝ] Trace T EnergySpace)
    (A : X →L[ℝ] Trace T (Space →ᵇ AcousticFibre)) :
    X →L[ℝ] X →L[ℝ] Trace T EnergySpace :=
  -(∑ i : Fin 3, weightedSoundBilinearComponent ha hR Z D A i)

private def weightedSoundBilinearSliceComponent {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (A : Space →ᵇ AcousticFibre) (Z : EnergySpace) (D : Fin 3 → EnergySpace) (i : Fin 3) : EnergySpace :=
  boundedHilbertSpatialMultiplier ((soundPrincipal (axis i)).compLeftContinuousBounded Space A)
    (scalarSoundMultiplier (reciprocalWeightPath a R ha)
      (D i-scalarSoundMultiplier (logarithmicDerivativePath a hR i) Z))

/-- The ordered bilinear residual on one spatial energy slice. -/
def weightedSoundBilinearSlice {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (A : Space →ᵇ AcousticFibre) (Z : EnergySpace) (D : Fin 3 → EnergySpace) : EnergySpace :=
  -(∑ i : Fin 3, weightedSoundBilinearSliceComponent ha hR A Z D i)

set_option maxHeartbeats 5000000 in
theorem weightedSoundBilinearFromReadouts_apply {T a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : X →L[ℝ] Trace T EnergySpace) (D : Fin 3 → X →L[ℝ] Trace T EnergySpace)
    (A : X →L[ℝ] Trace T (Space →ᵇ AcousticFibre)) (U V : X) (t : Icc (0:ℝ) T) :
    weightedSoundBilinearFromReadouts ha hR Z D A U V t =
      weightedSoundBilinearSlice ha hR (A U t) (Z V t) (fun i => D i V t) := by
  let P := weightedSoundBilinearComponent ha hR Z D A
  change (-(∑ i : Fin 3, P i) : X →L[ℝ] X →L[ℝ] Trace T EnergySpace) U V t = _
  calc
    _ = -(∑ i : Fin 3, P i U V t) := by
      simp only [neg_apply,sum_apply,ContinuousMap.neg_apply,ContinuousMap.sum_apply]
    _ = _ := rfl

set_option maxHeartbeats 5000000 in
theorem weightedSoundBilinearSlice_ae {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (A : Space →ᵇ AcousticFibre) (Z : EnergySpace) (D : Fin 3 → EnergySpace)
    (u v : Space → AcousticFibre) (hAu : (A : Space → AcousticFibre) =ᵐ[volume] u)
    (hv₀ : (Z : Space → AcousticFibre) =ᵐ[volume] v)
    (hDv : ∀ i, (D i : Space → AcousticFibre) =ᵐ[volume] directional (axis i) v) :
    (weightedSoundBilinearSlice ha hR A Z D : Space → AcousticFibre) =ᵐ[volume]
      weightedSoundBilinearValue a R u v := by
  let W := reciprocalWeightPath a R ha
  let G := logarithmicDerivativePath a hR
  let P := weightedSoundBilinearSliceComponent ha hR A Z D
  change ((-(∑ i : Fin 3, P i) : EnergySpace) : Space → AcousticFibre) =ᵐ[volume]
    weightedSoundBilinearValue a R u v
  have hP (i : Fin 3) : (P i : Space → AcousticFibre) =ᵐ[volume] fun x =>
      (conjugatingWeight a R x)⁻¹ • soundPrincipal (axis i) (u x)
        (directional (axis i) v x-(conjugatingLogGradient a R x i) • v x) := by
    let F := (soundPrincipal (axis i)).compLeftContinuousBounded Space A
    let y := D i-scalarSoundMultiplier (G i) Z
    have hL : P i = boundedHilbertSpatialMultiplier F (scalarSoundMultiplier W y) := rfl
    rw [hL]
    filter_upwards [boundedHilbertSpatialMultiplier_ae F (scalarSoundMultiplier W y),
      scalarSoundMultiplier_ae W y, scalarSoundMultiplier_ae (G i) Z,
      Lp.coeFn_sub (D i) (scalarSoundMultiplier (G i) Z), hAu,hDv i,hv₀]
      with x hM hW hG hY hA hD hZ
    change y x = D i x-scalarSoundMultiplier (G i) Z x at hY
    rw [hM,hW,hY,hG,hZ,hD]
    change soundPrincipal (axis i) (A x)
      ((conjugatingWeight a R x)⁻¹ • (directional (axis i) v x-(conjugatingLogGradient a R x i) • v x)) = _
    rw [hA,map_smul]
  filter_upwards [Lp.coeFn_neg (∑ i : Fin 3, P i),
    Lp.coeFn_fun_finsetSum Finset.univ P,ae_all_iff.mpr hP]
    with x hNeg hSum hEach
  rw [hNeg]
  change -(∑ i : Fin 3, P i) x = _
  rw [hSum]
  simp only [hEach,weightedSoundBilinearValue,directional]

set_option maxHeartbeats 8000000 in
theorem weightedSoundBilinearFromReadouts_ae
    {T a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : X →L[ℝ] Trace T EnergySpace) (D : Fin 3 → X →L[ℝ] Trace T EnergySpace)
    (A : X →L[ℝ] Trace T (Space →ᵇ AcousticFibre))
    (hA : ∀ U t, (Z U t : Space → AcousticFibre) =ᵐ[volume] (A U t : Space → AcousticFibre))
    (hD : ∀ U t u, ContDiff ℝ ∞ u → (Z U t : Space → AcousticFibre) =ᵐ[volume] u →
      ∀ i, (D i U t : Space → AcousticFibre) =ᵐ[volume] directional (axis i) u) :
      ∀ (U V : X) (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre),
        Continuous u → ContDiff ℝ ∞ v →
        (Z U t : Space → AcousticFibre) =ᵐ[volume] u →
        (Z V t : Space → AcousticFibre) =ᵐ[volume] v →
        (weightedSoundBilinearFromReadouts ha hR Z D A U V t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v := by
  intro U V t u v _ hv hu₀ hv₀
  rw [weightedSoundBilinearFromReadouts_apply ha hR Z D A U V t]
  exact weightedSoundBilinearSlice_ae ha hR (A U t) (Z V t) (fun i => D i V t)
    u v ((hA U t).symm.trans hu₀) hv₀ (hD V t v hv hv₀)

theorem exists_weightedSoundBilinear_of_value_and_derivative_readouts
    {T a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : X →L[ℝ] Trace T EnergySpace) (D : Fin 3 → X →L[ℝ] Trace T EnergySpace)
    (A : X →L[ℝ] Trace T (Space →ᵇ AcousticFibre))
    (hA : ∀ U t, (Z U t : Space → AcousticFibre) =ᵐ[volume] (A U t : Space → AcousticFibre))
    (hD : ∀ U t u, ContDiff ℝ ∞ u → (Z U t : Space → AcousticFibre) =ᵐ[volume] u →
      ∀ i, (D i U t : Space → AcousticFibre) =ᵐ[volume] directional (axis i) u) :
    ∃ B : X →L[ℝ] X →L[ℝ] Trace T EnergySpace,
      ∀ (U V : X) (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre),
        Continuous u → ContDiff ℝ ∞ v →
        (Z U t : Space → AcousticFibre) =ᵐ[volume] u →
        (Z V t : Space → AcousticFibre) =ᵐ[volume] v →
        (B U V t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v :=
  ⟨weightedSoundBilinearFromReadouts ha hR Z D A,
    weightedSoundBilinearFromReadouts_ae ha hR Z D A hA hD⟩

end ChaplyginBlowup.Acoustic
