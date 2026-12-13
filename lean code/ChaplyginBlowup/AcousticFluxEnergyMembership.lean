import ChaplyginBlowup.AcousticWeakFluxSourceIdentity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Square integrability of the actual undifferentiated flux commutator
and the leading term of its derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem memLp_weakSpatialFluxCommutator_of_bounded_words
    {μ : Measure SpaceTime} {l : List Space} {a : SpaceTime → ℝ} {u : List Space → SpaceTime → ℝ}
    (ha : ∀ j : List Space, j.length ≤ l.length →
      MemLp (orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a) ∞ μ)
    (hu : ∀ j : List Space, j.length < l.length → MemLp (u j) 2 μ) :
    MemLp (weakSpatialFluxCommutator a u l) 2 μ := by
  let f (p : List Space × List Space) (z : SpaceTime) :=
    u p.2 z*orderedDerivative (p.1.map fun d => ((0,d) : SpaceTime)) a z
  have hTerm (p : List Space × List Space) (hp : p ∈ commutatorPartitions l) : MemLp (f p) 2 μ := by
    have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
    simpa only [f,mul_comm] using
      (hu p.2 (commutatorPartitions_right_length hp)).mul' (r := 2) (ha p.1 (by omega))
  have hSum (P : List (List Space × List Space))
      (hP : ∀ p ∈ P, p ∈ commutatorPartitions l) : MemLp (P.map f).sum 2 μ := by
    induction P with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hTerm p (hP p List.mem_cons_self)).add
        (ih fun q hq => hP q (List.mem_cons_of_mem p hq))
  exact hSum (commutatorPartitions l) fun _ h => h

private theorem memLp_weakFluxFirstTerm_of_bounded_words
    {μ : Measure SpaceTime} {n : ℕ} (i : Fin (n+1) → Fin 3) (d : Space)
    {a : SpaceTime → ℝ} {u : List Space → SpaceTime → ℝ}
    (ha : ∀ j : Fin 3, MemLp (directional (spatialDirection j) a) ∞ μ)
    (hu : ∀ j : List Space, j.length = n+1 → MemLp (u j) 2 μ) :
    MemLp (weakFluxFirstTerm i d a u) 2 μ := by
  let F (k : Fin (n+1)) (z : SpaceTime) :=
    u (d::List.ofFn (fun j => axis (k.removeNth i j))) z*directional (spatialDirection (i k)) a z
  have hF (k : Fin (n+1)) : MemLp (F k) 2 μ := by
    let l := d::List.ofFn (fun j => axis (k.removeNth i j))
    have hl : l.length = n+1 := by simp only [l,List.length_cons,List.length_ofFn]
    simpa only [F,l,mul_comm] using (hu l hl).mul' (r := 2) (ha (i k))
  have hSum : MemLp (∑ k, F k) 2 μ := memLp_finsetSum' Finset.univ (fun k _ => hF k)
  have hEq : (∑ k, F k) = weakFluxFirstTerm i d a u := by
    funext z
    simp only [Finset.sum_apply,F,weakFluxFirstTerm]
  rwa [hEq] at hSum

set_option maxHeartbeats 9000000 in
/-- Read both flux membership hypotheses used by the acoustic energy
estimate. The undifferentiated commutator only uses strictly lower
field words, and the leading derivative uses the same-order field. -/
theorem memLp_acousticFluxEnergyTerms_of_bounded_words_contDiffOne
    {T : ℝ} {n : ℕ} (i : Fin (n+1) → Fin 3)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (U : List Space → Variables ℝ) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let O := Prod.fst ⁻¹' Ioo (0:ℝ) T
    let a (z : SpaceTime) := (c z)^3
    let b (j : Fin 3) (z : SpaceTime) := v z j
    ContDiffOn ℝ 1 c O → ContDiffOn ℝ 1 v O →
    (∀ l : List Space, l.length ≤ n+1 →
      MemLp (orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) a) ∞ μ ∧
      ∀ j : Fin 3, MemLp (orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) (b j)) ∞ μ) →
    (∀ l : List Space, l.length ≤ n+1 → MemLp (U l).kineticPair 2 μ) →
    MemLp (weakAcousticScalarCommutator c v U (List.ofFn fun j => axis (i j))) 2 μ ∧
    MemLp (weakAcousticFluxGradientFirst i (fun z => scalarFluxMap (c z) (v z)) U) 2 μ := by
  intro τ μ O a b hc hv hA hU
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q (j : Fin 3) := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)
  have hp (l : List Space) (hl : l.length ≤ n+1) : MemLp (U l).p 2 μ := P.comp_memLp' (hU l hl)
  have hq (l : List Space) (hl : l.length ≤ n+1) (j : Fin 3) :
      MemLp (fun z => (U l).q z j) 2 μ := (Q j).comp_memLp' (hU l hl)
  constructor
  · let l := List.ofFn fun j => axis (i j)
    have hLen : l.length = n+1 := List.length_ofFn
    unfold weakAcousticScalarCommutator
    apply MemLp.sub
    · exact memLp_weakSpatialFluxCommutator_of_bounded_words
        (fun j hj => (hA j (hj.trans_eq hLen)).1) (fun j hj => hp j (hj.le.trans_eq hLen))
    · apply memLp_finsetSum'
      intro k _
      exact memLp_weakSpatialFluxCommutator_of_bounded_words
        (fun j hj => (hA j (hj.trans_eq hLen)).2 k) (fun j hj => hq j (hj.le.trans_eq hLen) k)
  · have hSlot (d : Fin 3) : MemLp (weakAcousticFluxFirstSlot i d
        (fun z => scalarFluxMap (c z) (v z)) U) 2 μ := by
      let C := weakFluxFirstTerm i (axis d) a (fun l => (U l).p)
      let V (j : Fin 3) := weakFluxFirstTerm i (axis d) (b j) (fun l z => (U l).q z j)
      have hC : MemLp C 2 μ := memLp_weakFluxFirstTerm_of_bounded_words i (axis d)
        (fun j => (hA [axis j] (by simp)).1) (fun l hl => hp l hl.le)
      have hV (j : Fin 3) : MemLp (V j) 2 μ := memLp_weakFluxFirstTerm_of_bounded_words i (axis d)
        (fun k => (hA [axis k] (by simp)).2 j) (fun l hl => hq l hl.le j)
      have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
        change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0:ℝ) T
        rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      have hVsum : MemLp (∑ j, V j) 2 μ :=
        memLp_finsetSum' Finset.univ (fun j _ => hV j)
      refine (hC.sub hVsum).ae_eq ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hTime] with z hz
      have hO : IsOpen O := isOpen_Ioo.preimage continuous_fst
      have hc' := (hc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
      have hv' := (hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
      simpa only [Pi.sub_apply,Finset.sum_apply,C,V] using
        (weakScalarFluxFirstSlot_is_commutator i d hc' hv' U).symm
    let F (d : Fin 3) (z : SpaceTime) :=
      weakAcousticFluxFirstSlot i d (fun z => scalarFluxMap (c z) (v z)) U z • axis d
    have hF (d : Fin 3) : MemLp (F d) 2 μ :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis d)).comp_memLp' (hSlot d)
    have hSum : MemLp (∑ d, F d) 2 μ := memLp_finsetSum' Finset.univ (fun d _ => hF d)
    have hEq : (∑ d, F d) = weakAcousticFluxGradientFirst i
        (fun z => scalarFluxMap (c z) (v z)) U := by
      funext z
      simp only [Finset.sum_apply,F,weakAcousticFluxGradientFirst]
    rwa [hEq] at hSum


theorem memLp_acousticFluxEnergyTerms_of_bounded_words
    {T : ℝ} {n : ℕ} (i : Fin (n+1) → Fin 3)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (U : List Space → Variables ℝ) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let O := Prod.fst ⁻¹' Ioo (0:ℝ) T
    let a (z : SpaceTime) := (c z)^3
    let b (j : Fin 3) (z : SpaceTime) := v z j
    ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    (∀ l : List Space, l.length ≤ n+1 →
      MemLp (orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) a) ∞ μ ∧
      ∀ j : Fin 3, MemLp (orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) (b j)) ∞ μ) →
    (∀ l : List Space, l.length ≤ n+1 → MemLp (U l).kineticPair 2 μ) →
    MemLp (weakAcousticScalarCommutator c v U (List.ofFn fun j => axis (i j))) 2 μ ∧
    MemLp (weakAcousticFluxGradientFirst i (fun z => scalarFluxMap (c z) (v z)) U) 2 μ := by
  intro τ μ O a b hc hv
  exact memLp_acousticFluxEnergyTerms_of_bounded_words_contDiffOne i U (hc.of_le (by simp)) (hv.of_le (by simp))

end ChaplyginBlowup.Acoustic
