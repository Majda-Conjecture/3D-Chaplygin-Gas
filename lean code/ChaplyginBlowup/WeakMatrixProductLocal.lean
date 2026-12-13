import ChaplyginBlowup.OrderedSpatialCoefficient
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.SpatialL2ListSum

/-! Localized proof of the weak matrix product rule. Individual coefficient
derivatives need only be bounded on the compact support of a test function. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

local notation "L²" => HilbertSpatialL2 K

def matrixProductWord (A : Space → K →L[ℝ] K) (X : List Space → L²)
    (i : List (Fin 3)) : Space → K :=
  ((derivativePartitions i).map fun p x => orderedDerivative (p.1.map axis) A x (X (p.2.map axis) x)).sum

private theorem bounded_matrixProductWord_ae (A : Space → K →L[ℝ] K)
    (hA : ContDiff ℝ ∞ A) (s : List Space → ℝ) (hs : ∀ l x, ‖orderedDerivative l A x‖ ≤ s l)
    (X : List Space → L²) (i : List (Fin 3)) :
    (orderedJetProduct (spatialOrderedMultiplier hA s hs) X (i.map axis) : Space → K) =ᵐ[volume]
      matrixProductWord A X i := by
  simp only [matrixProductWord,orderedJetProduct,derivativePartitions_map,List.map_map]
  apply spatialL2_coe_listSum
  intro p _
  let l := p.1.map axis
  let hm : MemLp (orderedDerivative l A) ⊤ (volume : Measure Space) := memLp_top_of_bound
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hA.contDiffOn)).continuous.aestronglyMeasurable
    (s l) (Eventually.of_forall (hs l))
  exact spatialCoefficientL2_ae hm (X (p.2.map axis))

private theorem matrixProductWord_eqOn {O : Set Space} (hO : IsOpen O)
    {A B : Space → K →L[ℝ] K} (h : EqOn A B O)
    (X : List Space → L²) (i : List (Fin 3)) :
    EqOn (matrixProductWord A X i) (matrixProductWord B X i) O := by
  intro x hx
  unfold matrixProductWord
  generalize derivativePartitions i = parts
  induction parts with
  | nil => rfl
  | cons p qs ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    exact congrArg₂ (·+·) (congrArg (fun M : K →L[ℝ] K => M (X (p.2.map axis) x))
      (orderedDerivative_congr hO (p.1.map axis) h hx)) ih

private theorem inner_eq_of_test_support (u v : L²) (φ : SpatialTest K)
    (h : ∀ᵐ x ∂(volume : Measure Space), x ∈ tsupport (φ : Space → K) → u x = v x) :
    ⟪u,spatialTestL2 φ⟫ = ⟪v,spatialTestL2 φ⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,spatialTestL2_ae φ] with x hx hp
  rw [hp]
  by_cases hmem : x ∈ tsupport (φ : Space → K)
  · rw [hx hmem]
  · rw [image_eq_zero_of_notMem_tsupport hmem,inner_zero_right,inner_zero_right]

private theorem compact_matrix_sup (A : Space → K →L[ℝ] K) (hA : ContDiff ℝ ∞ A)
    (hc : HasCompactSupport A) (l : List Space) : ∃ B : ℝ, ∀ x, ‖orderedDerivative l A x‖ ≤ B := by
  have h (w : List Space) : HasCompactSupport (orderedDerivative w A) := by
    induction w with
    | nil => exact hc
    | cons e w ih => exact ih.fderiv_apply ℝ e
  exact (h l).exists_bound_of_continuous (contDiffOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ l hA.contDiffOn)).continuous

variable [CompleteSpace K]

set_option maxHeartbeats 3000000 in
/-- If the Leibniz sums lie in L² through order m, they give the actual weak
derivatives of A X. This applies even if the highest matrix derivative is unbounded. -/
theorem exists_localMatrixProduct_weakJets {m : ℕ}
    (A : Space → K →L[ℝ] K) (hA : ContDiff ℝ ∞ A)
    (X : List Space → L²) (hX : HasSpatialWeakDerivativesTo m X)
    (hLp : ∀ i : List (Fin 3), i.length ≤ m → MemLp (matrixProductWord A X i) 2 (volume : Measure Space)) :
    ∃ V : List Space → L², HasSpatialWeakDerivativesTo m V ∧
      ∀ i : List (Fin 3), i.length ≤ m →
        (V (i.map axis) : Space → K) =ᵐ[volume] matrixProductWord A X i := by
  classical
  let w (i : List (Fin 3)) : L² := if h : i.length ≤ m then (hLp i h).toLp _ else 0
  have hw (i : List (Fin 3)) (hi : i.length ≤ m) : (w i : Space → K) =ᵐ[volume] matrixProductWord A X i := by
    rw [show w i = _ from dif_pos hi]
    exact (hLp i hi).coeFn_toLp
  have haxes (i : List (Fin 3)) (hi : i.length < m) (k : Fin 3) :
      IsSpatialWeakDerivative (axis k) (w i) (w (k::i)) := by
    intro φ
    let ψ := TestFunction.lineDerivCLM (k := ⊤) ℝ (axis k) φ
    let support := tsupport (φ : Space → K) ∪ tsupport (ψ : Space → K)
    have hK : IsCompact support := φ.hasCompactSupport.union ψ.hasCompactSupport
    obtain ⟨r,hr,hball⟩ := hK.isBounded.subset_ball_lt 0 (0:Space)
    let χ : ContDiffBump (0:Space) := ⟨r,r+1,hr,lt_add_one _⟩
    let B (x : Space) := χ x • A x
    have hB : ContDiff ℝ ∞ B := χ.contDiff.smul hA
    have hBc : HasCompactSupport B := χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport B)
      (tsupport_smul_subset_left (χ : Space → ℝ) A)
    choose s hs using compact_matrix_sup B hB hBc
    have hEq : EqOn A B (Metric.ball (0:Space) r) := by
      intro x hx
      change A x = χ x • A x
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),one_smul]
    let M := spatialOrderedMultiplier hB s hs
    let D := orderedJetProduct M X
    have hDer : HasSpatialWeakDerivativesTo m D := by
      intro l e hl
      apply orderedJetProduct_weakDerivative
      intro p hp
      have hlen := derivativePartitions_length hp
      simpa only [add_comm] using (hX p.2 e (by omega)).spatialOrderedMultiplier hB s hs p.1
    have hpair (j : List (Fin 3)) (hj : j.length ≤ m) (f : SpatialTest K)
        (hf : tsupport (f : Space → K) ⊆ support) : ⟪w j,spatialTestL2 f⟫ = ⟪D (j.map axis),spatialTestL2 f⟫ := by
      apply inner_eq_of_test_support
      filter_upwards [hw j hj,bounded_matrixProductWord_ae B hB s hs X j] with x hx hd
      intro hmem
      exact hx.trans ((matrixProductWord_eqOn Metric.isOpen_ball hEq X j (hball (hf hmem))).trans hd.symm)
    change ⟪w (k::i),spatialTestL2 φ⟫ = -⟪w i,spatialTestL2 ψ⟫
    rw [hpair (k::i) (Nat.succ_le_of_lt hi) φ subset_union_left,hpair i hi.le ψ subset_union_right]
    exact hDer (i.map axis) (axis k) (by simpa only [List.length_map] using hi) φ
  refine ⟨(fun l => coordinateJetEvaluation l w),fun l e hl => coordinateJetEvaluation_finiteWeakDerivative w haxes l hl e,?_⟩
  intro i hi
  change ((coordinateJetEvaluation (i.map axis) w : L²) : Space → K) =ᵐ[volume] matrixProductWord A X i
  rw [coordinateJetEvaluation_map_axis]
  exact hw i hi

end ChaplyginBlowup.Acoustic
