import ChaplyginBlowup.OrderedPartitionCombinatorics
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The two factors of a Taylor increment have the same derivative
scale. In every actual Leibniz term only the increment is taken in L². -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

theorem memLp_orderedDerivative_taylorProduct
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Space → E →L[ℝ] F} {b : Space → E}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (w : List Space)
    (hw : ∀ e ∈ w, ‖e‖ ≤ 1) {r A B : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (coefficient : ∀ l : List Space, l.length ≤ w.length → (∀ e ∈ l, ‖e‖ ≤ 1) → ∀ x,
      ‖orderedDerivative l a x‖ ≤ A*r^l.length)
    (increment : ∀ l : List Space, l.length ≤ w.length → (∀ e ∈ l, ‖e‖ ≤ 1) →
      MemLp (orderedDerivative l b) 2 volume ∧ lpNorm (orderedDerivative l b) 2 volume ≤ B*r^l.length) :
    MemLp (orderedDerivative w (fun x => a x (b x))) 2 volume ∧
      lpNorm (orderedDerivative w (fun x => a x (b x))) 2 volume ≤ (2:ℝ)^w.length*(A*B*r^w.length) := by
  let L := derivativePartitions w
  let term (p : List Space × List Space) (x : Space) :=
    orderedDerivative p.1 a x (orderedDerivative p.2 b x)
  have measured (p : List Space × List Space) (hp : p ∈ L) :
      MemLp (term p) 2 volume ∧ lpNorm (term p) 2 volume ≤ A*B*r^w.length := by
    have count := derivativePartitions_length hp
    obtain ⟨selA,selB⟩ := derivativePartitions_subset hp
    have nA : p.1.length ≤ w.length := by omega
    have nB : p.2.length ≤ w.length := by omega
    obtain ⟨hLp,hSize⟩ := increment p.2 nB (fun e he => hw e (selB he))
    have smoothA := orderedDerivative_contDiffOn isOpen_univ p.1 ha.contDiffOn
    have smoothB := orderedDerivative_contDiffOn isOpen_univ p.2 hb.contDiffOn
    have hCont : Continuous (term p) :=
      (continuousOn_univ.mp smoothA.continuousOn).clm_apply (continuousOn_univ.mp smoothB.continuousOn)
    have hAr : 0 ≤ A*r^p.1.length := mul_nonneg hA (pow_nonneg hr _)
    have size (x : Space) : ‖term p x‖ ≤ (A*r^p.1.length)*‖orderedDerivative p.2 b x‖ :=
      ((orderedDerivative p.1 a x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (coefficient p.1 nA (fun e he => hw e (selA he)) x) (norm_nonneg _))
    have pointwise : ∀ᵐ x ∂(volume : Measure Space),
        ‖term p x‖ ≤ (A*r^p.1.length)*‖orderedDerivative p.2 b x‖ :=
      Filter.Eventually.of_forall size
    have hMem := hLp.of_le_mul hCont.aestronglyMeasurable pointwise
    have estimate : lpNorm (term p) 2 volume ≤ (A*r^p.1.length)*lpNorm (orderedDerivative p.2 b) 2 volume := by
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul pointwise (2:ℝ≥0∞)
      rw [← toReal_eLpNorm hMem.1,← toReal_eLpNorm hLp.1]
      simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hAr] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLp.eLpNorm_ne_top) h
    refine ⟨hMem,estimate.trans ?_⟩
    calc
      _ ≤ (A*r^p.1.length)*(B*r^p.2.length) := mul_le_mul_of_nonneg_left hSize hAr
      _ = _ := by rw [← count,pow_add]; ring
  have addTerms (l : List (List Space × List Space)) (hl : l ⊆ L) :
      MemLp (l.map term).sum 2 volume ∧ lpNorm (l.map term).sum 2 volume ≤ (l.length:ℝ)*(A*B*r^w.length) := by
    induction l with
    | nil => simp [MemLp.zero]
    | cons p l ih =>
      obtain ⟨hp,hpSize⟩ := measured p (hl List.mem_cons_self)
      obtain ⟨hs,hSize⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact ⟨hp.add hs,((lpNorm_add_le hp (by norm_num)).trans (add_le_add hpSize hSize)).trans_eq (add_comm _ _)⟩
  have formula : orderedDerivative w (fun x => a x (b x)) = (L.map term).sum := by
    funext x
    have sumAt (parts : List (List Space × List Space)) :
        (parts.map term).sum x = (parts.map (fun p => term p x)).sum := by
      induction parts with
      | nil => rfl
      | cons p rest ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
    rw [sumAt L]
    simpa only [L,term] using
      orderedDerivative_clm_apply isOpen_univ w ha.contDiffOn hb.contDiffOn (mem_univ x)
  rw [formula]
  simpa only [L,derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat] using addTerms L (fun _ h => h)

end ChaplyginBlowup.Sobolev
