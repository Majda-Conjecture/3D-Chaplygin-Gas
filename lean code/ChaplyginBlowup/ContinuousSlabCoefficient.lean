import ChaplyginBlowup.OrderedSpatialCoefficient
import ChaplyginBlowup.LagrangianFlow
import ChaplyginBlowup.TimeSobolevTrace
import ChaplyginBlowup.TimeSpaceOperatorField

/-! Operator-norm continuity of the actual spatial multipliers on a
closed slab. A bound on the first time derivative is sufficient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5800000 in
theorem exists_spatialOperator_of_firstTimeBound {T C D : ℝ} (hD : 0 ≤ D)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {F : SpaceTime → Space →L[ℝ] Space} (hF : ContDiffOn ℝ ∞ F O)
    (hB : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖F z‖ ≤ C)
    (hTime : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1,0) F z‖ ≤ D) :
    ∃ A : ℝ → SpatialL2 →L[ℝ] SpatialL2, ContinuousOn A (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space), A t u a = F (t,a) (u a) := by
  classical
  let A (t : ℝ) (a : Space) := if t ∈ Icc 0 T then F (t,a) else 0
  have hA (t : ℝ) : MemLp (A t) ∞ (volume : Measure Space) := by
    by_cases ht : t ∈ Icc 0 T
    · have hc : Continuous (fun a : Space => F (t,a)) :=
        continuousOn_univ.mp (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun a _ => hSlab ⟨ht,mem_univ a⟩))
      simpa only [A,if_pos ht] using memLp_top_of_bound hc.aestronglyMeasurable C
        (Eventually.of_forall fun a => hB (t,a) ⟨ht,mem_univ a⟩)
    · simpa only [A,if_neg ht] using memLp_top_const (μ := (volume : Measure Space)) (0:Space →L[ℝ] Space)
  refine ⟨spatialCoefficient A hA,?_,?_⟩
  · refine (spatialCoefficient_lipschitzOnWith A hA (L := ⟨D,hD⟩) ?_).continuousOn
    intro s hs t ht
    apply Eventually.of_forall
    intro a
    have hd (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivAt (fun y => F (y,a)) (directional (1,0) F (r,a)) r :=
      hasDerivAt_timeSlice (z := (r,a))
        ((hF.contDiffAt (hO.mem_nhds (hSlab ⟨hr,mem_univ a⟩))).differentiableAt (by simp))
    simp only [A,if_pos hs,if_pos ht,dist_eq_norm]
    exact (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt) (fun r hr => hTime (r,a) ⟨hr,mem_univ a⟩) ht hs
  · intro t ht u
    filter_upwards [operatorFieldOnL2_ae volume ((hA t).toLp (A t)) u,(hA t).coeFn_toLp] with a ha hf
    change spatialCoefficient A hA t u a = _ at ha
    rw [ha,hf,show A t a = F (t,a) from if_pos ht]

set_option maxHeartbeats 16000000 in
/-- The finite multiplier derivatives have both their exact weak product
rule and continuous operator values on the closed slab. -/
theorem exists_orderedSlabCoefficient_traceOperators {T : ℝ} (n : ℕ)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {F : SpaceTime → Space →L[ℝ] Space} (hF : ContDiffOn ℝ ∞ F O) :
    let J (l : List Space) := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    (∀ l : List Space, l.length ≤ n → ∃ C D : ℝ, 0 ≤ D ∧
      (∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖J l z‖ ≤ C) ∧
      ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1,0) (J l) z‖ ≤ D) →
    ∃ A : List Space → Trace T (SpatialL2 →L[ℝ] SpatialL2),
      (∀ (t : Icc (0:ℝ) T) (l : List Space), l.length ≤ n → ∀ u : SpatialL2,
        ∀ᵐ a ∂(volume : Measure Space), A l t u a = J l (t,a) (u a)) ∧
      ∀ (t : Icc (0:ℝ) T) (l : List Space) (e : Space), l.length < n →
        ∀ {u v : SpatialL2}, IsSpatialWeakDerivative e u v →
          IsSpatialWeakDerivative e (A l t u) (A l t v+A (e::l) t u) := by
  classical
  intro J hReg
  choose C D hD hCb hDb using hReg
  let I := Icc (0:ℝ) T
  have hJ (l : List Space) : ContDiffOn ℝ ∞ (J l) O := orderedDerivative_contDiffOn hO _ hF
  have hOp (l : List Space) (hl : l.length ≤ n) :
      ∃ A : ℝ → SpatialL2 →L[ℝ] SpatialL2, ContinuousOn A I ∧
        ∀ t ∈ I, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space), A t u a = J l (t,a) (u a) :=
    exists_spatialOperator_of_firstTimeBound (hD l hl) hO hSlab (hJ l) (hCb l hl) (hDb l hl)
  choose M hM hRep using hOp
  let A (l : List Space) : Trace T (SpatialL2 →L[ℝ] SpatialL2) :=
    if hl : l.length ≤ n then ⟨fun t => M l hl t, (hM l hl).domRestrict⟩ else 0
  have hA (t : I) (l : List Space) (hl : l.length ≤ n) (u : SpatialL2) :
      ∀ᵐ a ∂(volume : Measure Space), A l t u a = J l (t,a) (u a) := by
    let N : Trace T (SpatialL2 →L[ℝ] SpatialL2) := ⟨fun t => M l hl t,(hM l hl).domRestrict⟩
    have hEq : A l = N := dif_pos hl
    rw [hEq]
    change ∀ᵐ a ∂(volume : Measure Space), M l hl t u a = J l (t,a) (u a)
    exact hRep l hl t t.property u
  refine ⟨A,hA,?_⟩
  intro t l e hl u v hWeak
  let B (l : List Space) (a : Space) := J l (t,a)
  have hSmooth (l : List Space) : ContDiff ℝ ∞ (B l) :=
    contDiffOn_univ.mp ((hJ l).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun a _ => hSlab ⟨t.property,mem_univ a⟩))
  have hB (l : List Space) (hl : l.length ≤ n) (a : Space) : ‖B l a‖ ≤ C l hl :=
    hCb l hl (t,a) ⟨t.property,mem_univ a⟩
  have hMem (l : List Space) (hl : l.length ≤ n) : MemLp (B l) ∞ (volume : Measure Space) :=
    memLp_top_of_bound (hSmooth l).continuous.aestronglyMeasurable (C l hl) (Eventually.of_forall (hB l hl))
  have hOpEq (l : List Space) (hl : l.length ≤ n) :
      A l t = spatialCoefficientL2 (hMem l hl) := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [hA t l hl f,spatialCoefficientL2_ae (hMem l hl) f] with a ha hb
    exact ha.trans hb.symm
  have hNext (d : Space) : (d::l).length ≤ n := hl
  have hDer (d : Space) (a : Space) : fderiv ℝ (B l) a d = B (d::l) a := by
    have hz : ((t:ℝ),a) ∈ Icc 0 T ×ˢ (univ : Set Space) := ⟨t.property,mem_univ a⟩
    have hp := (hJ l).contDiffAt (hO.mem_nhds (hSlab hz))
    have hAt : HasFDerivAt (B l) ((fderiv ℝ (J l) (t,a)).comp (inr ℝ ℝ Space)) a :=
      (hp.differentiableAt (by simp)).hasFDerivAt.comp a (hasFDerivAt_prodMk_right (t:ℝ) a)
    exact congrArg (fun L : Space →L[ℝ] (Space →L[ℝ] Space) => L d) hAt.fderiv
  let K := ∑ i : Fin 3, C (axis i::l) (hNext (axis i))
  have hN (a : Space) : ‖fderiv ℝ (B l) a‖ ≤ K := by
    refine (opNorm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hDer]
    exact hB (axis i::l) (hNext (axis i)) a
  have hK : 0 ≤ K := (norm_nonneg (fderiv ℝ (B l) (0:Space))).trans (hN (0:Space))
  rw [hOpEq l hl.le,hOpEq (e::l) (hNext e)]
  exact hWeak.coefficient_of_successor (hMem l hl.le) (hMem (e::l) (hNext e))
    ((hSmooth l).of_le (by simp)) hK hN (funext fun a => (hDer e a).symm)

end ChaplyginBlowup.Acoustic
