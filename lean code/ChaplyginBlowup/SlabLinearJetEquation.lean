import ChaplyginBlowup.OrderedJetProduct
import ChaplyginBlowup.SpatialWeakTraceDerivative

/-! Regularity of the same forced solution in time follows by taking the
true spatial weak derivatives of the physical equation. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K
local notation "Word" => List (Fin 3)

def slabLinearJetRhs {T : ℝ}
    (A : Fin 3 → Word → Trace T (L² →L[ℝ] L²)) (B : Word → Trace T (L² →L[ℝ] L²))
    (F U : Word → Trace T L²) (l : Word) : Trace T L² := by
  let P (G : Word → Trace T (L² →L[ℝ] L²)) (V : Word → Trace T L²) (t : Icc (0:ℝ) T) :=
    orderedJetProduct (fun j => G j t) (fun j => V j t) l
  have hP (G : Word → Trace T (L² →L[ℝ] L²)) (V : Word → Trace T L²) : Continuous (P G V) := by
    let h (p : Word × Word) (t : Icc (0:ℝ) T) := G p.1 t (V p.2 t)
    have hf (p : Word × Word) : Continuous (h p) := (G p.1).continuous.clm_apply (V p.2).continuous
    have hSum (s : List (Word × Word)) : Continuous (fun t => (s.map (fun p => h p t)).sum) := by
      induction s with
      | nil => exact continuous_const
      | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        exact continuous_add.comp ((hf p).prodMk ih)
    exact hSum (derivativePartitions l)
  exact ⟨fun t => (∑ i, P (A i) (fun j => U (j++[i])) t) + P B U t + F l t,
    ((continuous_finsetSum Finset.univ (fun i _ => hP (A i) (fun j => U (j++[i])))).add
      (hP B U)).add (F l).continuous⟩

theorem slabLinearJetRhs_apply {T : ℝ}
    (A : Fin 3 → Word → Trace T (L² →L[ℝ] L²)) (B : Word → Trace T (L² →L[ℝ] L²))
    (F U : Word → Trace T L²) (l : Word) (t : Icc (0:ℝ) T) :
    slabLinearJetRhs A B F U l t = (∑ i, orderedJetProduct (fun j => A i j t)
      (fun j => U (j++[i]) t) l) + orderedJetProduct (fun j => B j t) (fun j => U j t) l + F l t := rfl

theorem slabLinearJetRhs_nil {T : ℝ}
    (A : Fin 3 → Word → Trace T (L² →L[ℝ] L²)) (B : Word → Trace T (L² →L[ℝ] L²))
    (F U : Word → Trace T L²) (t : Icc (0:ℝ) T) :
    slabLinearJetRhs A B F U [] t = (∑ i, A i [] t (U [i] t)) + B [] t (U [] t) + F [] t := by
  simp only [slabLinearJetRhs_apply,orderedJetProduct_nil,List.nil_append]

set_option maxHeartbeats 4600000 in
theorem slabLinearJetRhs_weakDerivative {T : ℝ}
    (A : Fin 3 → Word → Trace T (L² →L[ℝ] L²)) (B : Word → Trace T (L² →L[ℝ] L²))
    (F U : Word → Trace T L²)
    (hA : ∀ t i j d {u u' : L²}, IsSpatialWeakDerivative (axis d) u u' →
      IsSpatialWeakDerivative (axis d) (A i j t u) (A i (d::j) t u + A i j t u'))
    (hB : ∀ t j d {u u' : L²}, IsSpatialWeakDerivative (axis d) u u' →
      IsSpatialWeakDerivative (axis d) (B j t u) (B (d::j) t u + B j t u'))
    (hF : ∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t))
    (hU : ∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t))
    (t : Icc (0:ℝ) T) (l : Word) (d : Fin 3) :
    IsSpatialWeakDerivative (axis d) (slabLinearJetRhs A B F U l t) (slabLinearJetRhs A B F U (d::l) t) := by
  have hP (i : Fin 3) := orderedJetProduct_weakDerivative (fun j => A i j t)
    (fun j => U (j++[i]) t) l d (axis d) (fun p _ => hA t i p.1 d (hU t (p.2++[i]) d))
  have hQ := orderedJetProduct_weakDerivative (fun j => B j t) (fun j => U j t)
    l d (axis d) (fun p _ => hB t p.1 d (hU t p.2 d))
  rw [slabLinearJetRhs_apply,slabLinearJetRhs_apply]
  apply IsSpatialWeakDerivative.add _ (hF t l d)
  apply IsSpatialWeakDerivative.add _ hQ
  intro φ
  rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hP i φ

theorem hasDerivWithinAt_slabLinearJets {T : ℝ} (hT : 0 ≤ T)
    (A : Fin 3 → Word → Trace T (L² →L[ℝ] L²)) (B : Word → Trace T (L² →L[ℝ] L²))
    (F U : Word → Trace T L²)
    (hA : ∀ t i j d {u u' : L²}, IsSpatialWeakDerivative (axis d) u u' →
      IsSpatialWeakDerivative (axis d) (A i j t u) (A i (d::j) t u + A i j t u'))
    (hB : ∀ t j d {u u' : L²}, IsSpatialWeakDerivative (axis d) u u' →
      IsSpatialWeakDerivative (axis d) (B j t u) (B (d::j) t u + B j t u'))
    (hF : ∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t))
    (hU : ∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t))
    (h₀ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (U []))
      ((∑ i, A i [] t (U [i] t)) + B [] t (U [] t) + F [] t) (Icc 0 T) t) :
    ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (U l))
      (slabLinearJetRhs A B F U l t) (Icc 0 T) t := by
  apply hasDerivWithinAt_spatialWeakTraces hT axis U (slabLinearJetRhs A B F U) hU
    (slabLinearJetRhs_weakDerivative A B F U hA hB hF hU)
  intro t
  rw [slabLinearJetRhs_nil]
  exact h₀ t

end ChaplyginBlowup.TimeSobolev
