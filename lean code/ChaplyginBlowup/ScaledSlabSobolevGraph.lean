import ChaplyginBlowup.ScaledSlabTimeJetGraph
import ChaplyginBlowup.ScaledSpatialJetInclusion
import ChaplyginBlowup.AcousticGradientConstraint
import ChaplyginBlowup.AcousticSymmetricCoefficient

/-! The manuscript's E and F spaces use one closed time derivative graph
with respectively two and one normalized derivatives. The acoustic
initial value is a continuous linear coordinate of the same physical field. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Spatial order drops by one at each adjacent time derivative. -/
def slabSobolevSpatialStep (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {freq : ℝ} (hf : 0 < freq) (order q : ℕ) (i : Fin q) :
    scaledSpatialJetGraph (K := K) freq (order-i.castSucc.val) →L[ℝ]
      scaledSpatialJetGraph (K := K) freq (order-i.succ.val) :=
  lowerScaledSpatialJetGraph hf (Nat.sub_le_sub_left (Nat.le_succ i.val) order)

/-- Each time coordinate is stored with its prescribed factor
`freq⁻ʰ` and in the spatial order reduced by that derivative. -/
abbrev scaledSlabSobolevGraph (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (q j : ℕ) :=
  scaledSlabTimeJetGraph (q := q) (H := fun i => scaledSpatialJetGraph (K := K) freq (j-i.val))
    hT freq (slabSobolevSpatialStep K hf j q)

abbrev ScaledSoundCorrectionSpace {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ) :=
  scaledSlabSobolevGraph AcousticFibre hT hf 2 b

abbrev ScaledSoundSourceSpace {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ) :=
  scaledSlabSobolevGraph AcousticFibre hT hf 1 b

/-- The physical weighted value at a time uses the order-zero spatial
derivative of the time-zero coordinate. -/
def scaledSlabSobolevValue {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (q j : ℕ)
    (t : Icc (0:ℝ) T) : scaledSlabSobolevGraph K hT hf q j →L[ℝ] HilbertSpatialL2 K := by
  let I := Icc (0:ℝ) T
  let H (i : Fin (q+1)) := scaledSpatialJetGraph (K := K) freq (j-i.val)
  let jetZero : SpatialJetIndex j := ⟨⟨0,Nat.zero_lt_succ j⟩,Fin.elim0⟩
  let R := (spatialJetRead freq j jetZero).comp ((scaledSpatialJetGraph (K := K) freq j).subtypeL)
  let select : (∀ i : Fin (q+1), Trace T (H i)) →L[ℝ] Trace T (H 0) :=
    ContinuousLinearMap.proj 0
  let evaluate : Trace T (H 0) →L[ℝ] H 0 := ContinuousMap.evalCLM ℝ t
  exact (R.comp (evaluate.comp select)).comp (scaledSlabSobolevGraph K hT hf q j).subtypeL

/-- Evaluation of the weighted acoustic correction at the left endpoint
is the closed linear constraint used at each Newton step. -/
def scaledSlabSoundInitial {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ) :
    ScaledSoundCorrectionSpace hT hf b →L[ℝ] HilbertSpatialL2 ℝ :=
  acousticScalarL2.comp (scaledSlabSobolevValue hT hf 2 b (leftEndpoint hT))

theorem isClosed_scaledSlabSoundInitial_zero {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (b : ℕ) : IsClosed {U : ScaledSoundCorrectionSpace hT hf b | scaledSlabSoundInitial hT hf b U = 0} :=
  isClosed_eq (scaledSlabSoundInitial hT hf b).continuous continuous_const

end ChaplyginBlowup.Acoustic
