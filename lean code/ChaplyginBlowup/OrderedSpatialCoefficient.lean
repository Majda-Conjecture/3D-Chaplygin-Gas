import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.SpatialCoefficientTimeContinuity
import ChaplyginBlowup.TimeSobolevTrace

/-! Genuine derivatives of a bounded smooth coefficient act on the
physical spatial Hilbert space and obey the ordered weak product rule. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem orderedCoefficient_smooth {A : Space → K →L[ℝ] K}
    (hA : ContDiff ℝ ∞ A) (l : List Space) : ContDiff ℝ ∞ (orderedDerivative l A) :=
  contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hA.contDiffOn)

def spatialOrderedMultiplier {A : Space → K →L[ℝ] K}
    (hA : ContDiff ℝ ∞ A) (b : List Space → ℝ)
    (hb : ∀ l x, ‖orderedDerivative l A x‖ ≤ b l) (l : List Space) :
    HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K :=
  spatialCoefficientL2 (memLp_top_of_bound (orderedCoefficient_smooth hA l).continuous.aestronglyMeasurable
    (b l) (Eventually.of_forall (hb l)))

theorem spatialOrderedMultiplier_nil {A : Space → K →L[ℝ] K}
    (hA : ContDiff ℝ ∞ A) (b : List Space → ℝ)
    (hb : ∀ l x, ‖orderedDerivative l A x‖ ≤ b l)
    (hMem : MemLp A ∞ (volume : Measure Space)) :
    spatialOrderedMultiplier hA b hb [] = spatialCoefficientL2 hMem := rfl

theorem spatialOrderedMultiplier_norm_le {A : Space → K →L[ℝ] K}
    (hA : ContDiff ℝ ∞ A) (b : List Space → ℝ)
    (hb : ∀ l x, ‖orderedDerivative l A x‖ ≤ b l) (l : List Space) :
    ‖spatialOrderedMultiplier hA b hb l‖ ≤ b l :=
  spatialCoefficientL2_norm_le _ ((norm_nonneg _).trans (hb l 0)) (Eventually.of_forall (hb l))

variable [CompleteSpace K]

theorem IsSpatialWeakDerivative.spatialOrderedMultiplier
    {A : Space → K →L[ℝ] K} (hA : ContDiff ℝ ∞ A) (b : List Space → ℝ)
    (hb : ∀ l x, ‖orderedDerivative l A x‖ ≤ b l) (l : List Space)
    {e : Space} {u v : HilbertSpatialL2 K} (h : IsSpatialWeakDerivative e u v) :
    let B := spatialOrderedMultiplier hA b hb
    IsSpatialWeakDerivative e (B l u) (B l v+B (e::l) u) := by
  intro B
  have hC : ContDiff ℝ 1 (orderedDerivative l A) := (orderedCoefficient_smooth hA l).of_le (by simp)
  let D := ∑ i : Fin 3, b (axis i::l)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hb (axis i::l) 0)
  have hNorm (x : Space) : ‖fderiv ℝ (orderedDerivative l A) x‖ ≤ D :=
    (opNorm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => hb (axis i::l) x)
  exact h.coefficient_of_successor _ _ hC hD hNorm (rfl : orderedDerivative (e::l) A = _)

end ChaplyginBlowup

namespace ChaplyginBlowup.TimeSobolev

open scoped NNReal

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Trace of the actual spatial ordered multiplier. The uniform coefficient
modulus is inherited in operator norm on the whole closed time interval. -/
def spatialOrderedMultiplierTrace {T : ℝ}
    (A : Icc (0:ℝ) T → Space → K →L[ℝ] K)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l)
    (l : List Space) (L : ℝ≥0)
    (hL : ∀ t s x, ‖orderedDerivative l (A t) x-orderedDerivative l (A s) x‖ ≤ L*dist t s) :
    Trace T (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K) := by
  let P (t : Icc (0:ℝ) T) := spatialOrderedMultiplier (hA t) b (hb t) l
  let C (t : Icc (0:ℝ) T) := orderedDerivative l (A t)
  have hC (t : Icc (0:ℝ) T) : MemLp (C t) ∞ (volume : Measure Space) :=
    memLp_top_of_bound (orderedCoefficient_smooth (hA t) l).continuous.aestronglyMeasurable
      (b l) (Eventually.of_forall (hb t l))
  have h := spatialCoefficientL2_lipschitzOn (S := (univ : Set (Icc (0:ℝ) T))) hC
    (L := L) (fun t _ s _ => Eventually.of_forall (hL t s))
  exact ⟨P, (lipschitzOnWith_univ.mp h).continuous⟩

theorem spatialOrderedMultiplierTrace_apply {T : ℝ}
    (A : Icc (0:ℝ) T → Space → K →L[ℝ] K)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l)
    (l : List Space) (L : ℝ≥0)
    (hL : ∀ t s x, ‖orderedDerivative l (A t) x-orderedDerivative l (A s) x‖ ≤ L*dist t s)
    (t : Icc (0:ℝ) T) :
    spatialOrderedMultiplierTrace A hA b hb l L hL t = spatialOrderedMultiplier (hA t) b (hb t) l := rfl

end ChaplyginBlowup.TimeSobolev
