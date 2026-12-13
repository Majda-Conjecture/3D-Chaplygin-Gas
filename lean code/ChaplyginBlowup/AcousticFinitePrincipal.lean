import ChaplyginBlowup.AcousticSymmetricCoefficient
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The physical principal operators on the closed slab and their finite
spatial derivatives. The multiplier family is indexed only by words of
length at most the chosen order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5500000 in
private theorem finite_spatialMultiplier_family {T : ℝ} {n : ℕ}
    {A : Icc (0:ℝ) T → Space → AcousticFibre →L[ℝ] AcousticFibre}
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (h : HasContinuousBoundedSpatialDerivativesTo n A) :
    ∃ M : ∀ (l : List Space), l.length ≤ n →
        Icc (0:ℝ) T → EnergySpace →L[ℝ] EnergySpace,
      (∀ l hl, Continuous (M l hl)) ∧
      (∀ l hl t (w : EnergySpace), (M l hl t w : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (A t) x (w x)) ∧
      ∀ (l : List Space) (hl : l.length < n) t e {w z : EnergySpace},
        IsSpatialWeakDerivative e w z →
        IsSpatialWeakDerivative e (M l hl.le t w)
          (M l hl.le t z + M (e::l) (Nat.succ_le_of_lt hl) t w) := by
  choose H hH hRep using h
  have hMem (l : List Space) (hl : l.length ≤ n) (t : Icc (0:ℝ) T) :
      MemLp (orderedDerivative l (A t)) ⊤ (volume : Measure Space) := by
    have hs := (contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ l (hA t).contDiffOn)).continuous
    apply memLp_top_of_bound hs.aestronglyMeasurable ‖H l hl t‖
    exact Eventually.of_forall fun x => hRep l hl t x ▸ (H l hl t).norm_coe_le_norm x
  let M (l : List Space) (hl : l.length ≤ n) (t : Icc (0:ℝ) T) :=
    spatialCoefficientL2 (hMem l hl t)
  refine ⟨M,?_,fun l hl t w => spatialCoefficientL2_ae (hMem l hl t) w,?_⟩
  · intro l hl
    refine Metric.continuous_iff.mpr fun s ε hε => ?_
    obtain ⟨δ,hδ,hSmall⟩ := Metric.continuousAt_iff.mp (hH l hl).continuousAt (ε/2) (half_pos hε)
    refine ⟨δ,hδ,fun t ht => ?_⟩
    rw [dist_eq_norm]
    change ‖spatialCoefficientL2 (hMem l hl t) - spatialCoefficientL2 (hMem l hl s)‖ < ε
    rw [← spatialCoefficientL2_sub]
    refine (spatialCoefficientL2_norm_le _ (half_pos hε).le (Eventually.of_forall fun x => ?_)).trans_lt
      (half_lt_self hε)
    change ‖orderedDerivative l (A t) x-orderedDerivative l (A s) x‖ ≤ ε/2
    rw [← hRep l hl t x,← hRep l hl s x,← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans (hSmall ht).le
  · intro l hl t e w z hz
    let D := ∑ i : Fin 3, ‖H (axis i::l) (Nat.succ_le_of_lt hl) t‖
    have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hDiff : ContDiff ℝ 1 (orderedDerivative l (A t)) :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hA t).contDiffOn)).of_le (by simp)
    have hBound (x : Space) : ‖fderiv ℝ (orderedDerivative l (A t)) x‖ ≤ D := by
      refine (opNorm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => ?_)
      change ‖orderedDerivative (axis i::l) (A t) x‖ ≤ _
      rw [← hRep (axis i::l) (Nat.succ_le_of_lt hl) t x]
      exact (H (axis i::l) (Nat.succ_le_of_lt hl) t).norm_coe_le_norm x
    exact hz.coefficient_of_successor (hMem l hl.le t) (hMem (e::l) (Nat.succ_le_of_lt hl) t)
      hDiff hD hBound rfl

set_option maxHeartbeats 4500000 in
/-- The actual principal derivatives through `n) act on the spatial energy
space and satisfy their finite weak product rule, using `n+2` background
derivatives. The coefficient traces are continuous on the closed slab. -/
theorem exists_acousticPrincipal_finiteMultiplier_family {T : ℝ} (n : ℕ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (e : Space) :
    let A (t : Icc (0:ℝ) T) (x : Space) := acousticPrincipal e (c (t,x)) (v (t,x))
    ∃ M : ∀ (l : List Space), l.length ≤ n →
        Icc (0:ℝ) T → EnergySpace →L[ℝ] EnergySpace,
      (∀ l hl, Continuous (M l hl)) ∧
      (∀ l hl t (w : EnergySpace), (M l hl t w : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (A t) x (w x)) ∧
      ∀ (l : List Space) (hl : l.length < n) t d {w z : EnergySpace},
        IsSpatialWeakDerivative d w z →
        IsSpatialWeakDerivative d (M l hl.le t w)
          (M l hl.le t z + M (d::l) (Nat.succ_le_of_lt hl) t w) := by
  intro A
  let F (t : Icc (0:ℝ) T) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hF (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (F t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hTrace : HasContinuousBoundedSpatialDerivativesTo n F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G F hF hG hG₀
  let P := ((ContinuousLinearMap.id ℝ ℝ).smulRight (acousticExchange e)).comp (WithLp.fstL 2 ℝ ℝ Space)
  let Q := ((ContinuousLinearMap.id ℝ ℝ).smulRight (-ContinuousLinearMap.id ℝ AcousticFibre)).comp
    ((innerSL ℝ e).comp (WithLp.sndL 2 ℝ ℝ Space))
  let L := P+Q
  have hMap (t : Icc (0:ℝ) T) (x : Space) : L (F t x) = acousticPrincipal e (c (t,x)-1) (v (t,x)) := by
    change (c (t,x)-1) • acousticExchange e +
      ⟪e,v (t,x)⟫ • (-ContinuousLinearMap.id ℝ AcousticFibre) = _
    rw [real_inner_comm (v (t,x)) e,smul_neg,← neg_smul,acousticPrincipal,add_comm]
  have hEq : (fun t x => L (F t x)+acousticExchange e) = A := by
    funext t x
    rw [hMap]
    have hShift : (c (t,x)-1) • acousticExchange e + acousticExchange e = c (t,x) • acousticExchange e :=
      calc
        _ = ((c (t,x)-1)+1) • acousticExchange e := by
          simpa only [one_smul] using (add_smul (c (t,x)-1) (1:ℝ) (acousticExchange e)).symm
        _ = _ := by rw [sub_add_cancel]
    simp only [A,acousticPrincipal,add_assoc,hShift]
  apply finite_spatialMultiplier_family (fun t => acousticPrincipal_contDiff e (hc t) (hv t))
  change HasContinuousBoundedSpatialDerivativesTo n A
  rw [← hEq]
  exact (hTrace.map L hF).add (HasContinuousBoundedSpatialDerivativesTo.const (acousticExchange e))
    (fun t => L.contDiff.comp (hF t)) (fun _ => contDiff_const)

end ChaplyginBlowup.Acoustic
