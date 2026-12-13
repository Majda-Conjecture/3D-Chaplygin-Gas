import ChaplyginBlowup.SeedInversePositionProductJets
import ChaplyginBlowup.SeedWeightedSpatialJets
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The spatial Leibniz estimates for the material inverse matrix.
One factor in each product is measured in the original weighted space. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

abbrev FlowMatrix := Space →L[ℝ] Space

theorem flowMatrix_mul_eq_comp (A B : FlowMatrix) : A*B = A.comp B := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,comp_apply]

abbrev weightedMatrixSpatialJets (a R A r M : ℝ) (U : Space → FlowMatrix) : Prop :=
  WeightedSpatialJets a R A r M U

namespace weightedMatrixSpatialJets

theorem enlarge {a R A r r' M M' : ℝ} {U : Space → FlowMatrix}
    (data : weightedMatrixSpatialJets a R A r M U)
    (hr : 0 ≤ r) (h : r ≤ r') (hM : 0 ≤ M) (hM' : M ≤ M') :
    weightedMatrixSpatialJets a R A r' M' U :=
  WeightedSpatialJets.mono data le_rfl hr h hM hM'

theorem unweighted {a R A r M : ℝ} {U : Space → FlowMatrix}
    (data : weightedMatrixSpatialJets a R A r M U) (ha : 0 ≤ a) (m : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ m U x‖ ≤ M*weight m A r := by
  have one : 1 ≤ conjugatingWeight a R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      (div_nonneg ha (by norm_num))
  exact (le_mul_of_one_le_left (norm_nonneg _) one).trans ((data m).2.2 x)

set_option maxHeartbeats 2000000 in
theorem mul_left {a R A r K M : ℝ} {L U : Space → FlowMatrix}
    (data : weightedMatrixSpatialJets a R A r M U)
    (hL : ContDiff ℝ ∞ L) (hU : ContDiff ℝ ∞ U)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (cap : ∀ j x, ‖iteratedFDeriv ℝ j L x‖ ≤ K*weight j A r) :
    weightedMatrixSpatialJets a R A r (3*K*M) (fun x => L x*U x) := by
  intro m
  simpa only [max_self,compL_apply,← flowMatrix_mul_eq_comp] using
    weighted_bilinear_spatial_product_jets (ContinuousLinearMap.compL ℝ Space Space Space)
      (norm_compL_le ℝ Space Space Space) hL hU hM hK hr hr hA cap data m

set_option maxHeartbeats 2000000 in
theorem mul_right {a R A r K M : ℝ} {L U : Space → FlowMatrix}
    (data : weightedMatrixSpatialJets a R A r M U)
    (hL : ContDiff ℝ ∞ L) (hU : ContDiff ℝ ∞ U)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (cap : ∀ j x, ‖iteratedFDeriv ℝ j L x‖ ≤ K*weight j A r) :
    weightedMatrixSpatialJets a R A r (3*K*M) (fun x => U x*L x) := by
  intro m
  have hFlip : ‖(ContinuousLinearMap.compL ℝ Space Space Space).flip‖ ≤ 1 := by
    rw [opNorm_flip]
    exact norm_compL_le ℝ Space Space Space
  simpa only [max_self,flip_apply,compL_apply,← flowMatrix_mul_eq_comp] using
    weighted_bilinear_spatial_product_jets (ContinuousLinearMap.compL ℝ Space Space Space).flip
      hFlip hL hU hM hK hr hr hA cap data m

theorem neg {a R A r M : ℝ} {U : Space → FlowMatrix}
    (data : weightedMatrixSpatialJets a R A r M U) :
    weightedMatrixSpatialJets a R A r M (-U) := by
  intro m
  change MemLp (iteratedFDeriv ℝ m (-U)) _ _ ∧ _ ∧ _
  rw [iteratedFDeriv_neg]
  obtain ⟨hm,hn,hp⟩ := data m
  refine ⟨hm.neg,?_,fun x => ?_⟩
  · rw [lpNorm_neg]
    exact hn
  · simpa only [Pi.neg_apply,norm_neg] using hp x

theorem two_smul_sub {a R A r M N : ℝ} {U V : Space → FlowMatrix}
    (first : weightedMatrixSpatialJets a R A r M U) (second : weightedMatrixSpatialJets a R A r N V)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    weightedMatrixSpatialJets a R A r (2*M+N) ((2:ℝ) • U - V) := by
  intro m
  let P := iteratedFDeriv ℝ m U
  let Q := iteratedFDeriv ℝ m V
  let ν := densityMeasure fun x => conjugatingWeight a R x^2
  have diffU := contDiff_infty.mp hU m
  have diffV := contDiff_infty.mp hV m
  have scaledU : ContDiff ℝ m ((2:ℝ) • U) := by
    change ContDiff ℝ m (fun x => (2:ℝ) • U x)
    exact diffU.const_smul (2:ℝ)
  have scaled : iteratedFDeriv ℝ m ((2:ℝ) • U) = (2:ℝ) • P :=
    funext fun x => iteratedFDeriv_const_smul_apply (diffU.contDiffAt (x := x))
  have read : iteratedFDeriv ℝ m ((2:ℝ) • U - V) = (2:ℝ) • P-Q := by
    rw [iteratedFDeriv_sub scaledU diffV,scaled]
  change MemLp (iteratedFDeriv ℝ m ((2:ℝ) • U - V)) 2 ν ∧ _ ∧ _
  rw [read]
  obtain ⟨hm,hn,hp⟩ := first m
  obtain ⟨qm,qn,qp⟩ := second m
  have pm : MemLp ((2:ℝ) • P) 2 ν := hm.const_smul _
  refine ⟨pm.sub qm,?_,fun x => ?_⟩
  · refine (lpNorm_sub_le (g := Q) pm (by norm_num)).trans ?_
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num)) qn).trans_eq (by ring)
  · let χ := conjugatingWeight a R x
    have hχ : 0 ≤ χ := (conjugatingWeight_pos a R x).le
    calc
      χ*‖(((2:ℝ) • P)-Q) x‖ ≤ χ*(2*‖P x‖+‖Q x‖) := by
        apply mul_le_mul_of_nonneg_left _ hχ
        simpa only [Pi.sub_apply,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          using norm_sub_le ((2:ℝ) • P x) (Q x)
      _ = 2*(χ*‖P x‖)+χ*‖Q x‖ := by ring
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left (hp x) (by norm_num)) (qp x)).trans_eq (by ring)

end weightedMatrixSpatialJets
end ChaplyginBlowup.Seed
