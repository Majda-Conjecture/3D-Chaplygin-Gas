import ChaplyginBlowup.OrderedWordClmProductWeight
import ChaplyginBlowup.TransverseCoefficientEssentialBound
import ChaplyginBlowup.TransversePhysicalForcingMemLp

/-! Multiplication by the actual transported frame recovers the physical
amplitude with the same order weight and the two physical label measures. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev DerivativeWeight

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 15000000 in
theorem transversePhysical_frameReadout_orderedWeight
    {T ℓ w Rw : ℝ} {O : Set (Space × ℝ)} (hO : IsOpen O) (hCover : transverseLabelAngleRegion ℓ ⊆ O)
    (Q : Space × ℝ → Trace T (E →L[ℝ] F)) (W : Space × ℝ → Trace T E) (q : Trace T ℝ)
    (hQ : ContDiffOn ℝ ∞ Q O) (hW : ContDiffOn ℝ ∞ W O)
    {A rQ rW CQ HW : ℝ} (hA : 0 ≤ A) (hrQ : 0 ≤ rQ) (hrW : 0 ≤ rW)
    (hCQ : 0 ≤ CQ) (hHW : 0 ≤ HW)
    (hQJet : ∀ (t : Icc (0:ℝ) T) (z : transverseLabelAngleRegion ℓ) m,
      ‖orderedWordJet transverseLabelAngleAxis (fun x => Q x t) (z:Space × ℝ) m‖ ≤ CQ*weight m A rQ) :
    let ν₂ := transverseWeightedLabelAngleMeasure ℓ w Rw
    let νTop := transverseLabelAngleMeasure ℓ
    let WJet (m : ℕ) (t : Icc (0:ℝ) T) (z : transverseLabelAngleRegion ℓ) :=
      (q t)⁻¹ • orderedWordJet transverseLabelAngleAxis (fun x => W x t) (z:Space × ℝ) m
    (∀ m t, MemLp (WJet m t) 2 ν₂ ∧ MemLp (WJet m t) ∞ νTop ∧
      lpNorm (WJet m t) 2 ν₂+lpNorm (WJet m t) ∞ νTop ≤ HW*weight m A rW) →
    let U (x : Space × ℝ) := traceClmApply T (Q x) (W x)
    ContDiffOn ℝ ∞ U O ∧
    ∀ m t, let UJet (z : transverseLabelAngleRegion ℓ) :=
      (q t)⁻¹ • orderedWordJet transverseLabelAngleAxis (fun x => U x t) (z:Space × ℝ) m
    MemLp UJet 2 ν₂ ∧ MemLp UJet ∞ νTop ∧
      lpNorm UJet 2 ν₂+lpNorm UJet ∞ νTop ≤ (6*CQ*HW)*weight m A (max rQ rW) := by
  intro ν₂ νTop WJet hBudget U
  have hU : ContDiffOn ℝ ∞ U O := contDiffOn_traceClmApply hQ hW
  refine ⟨hU,fun m t => ?_⟩
  intro UJet
  have hLabel (z : transverseLabelAngleRegion ℓ) : (z:Space × ℝ) ∈ O := hCover z.property
  have hCont := continuous_orderedWordJet_of_trace hO Subtype.val continuous_subtype_val hLabel
    transverseLabelAngleAxis U hU m
  have hJetCont : Continuous UJet :=
    (hCont.comp (continuous_const.prodMk continuous_id)).const_smul (q t)⁻¹
  have hMatch : UJet = fun z : transverseLabelAngleRegion ℓ =>
      (q t)⁻¹ • orderedWordJet transverseLabelAngleAxis (fun x => Q x t (W x t)) (z:Space × ℝ) m := by
    have hEq : (fun x => U x t) = fun x => Q x t (W x t) := funext fun x => traceClmApply_apply _ _ t
    simp only [UJet,hEq]
  have hQ₀ (z : transverseLabelAngleRegion ℓ) : ‖Q z t‖ ≤ CQ := by
    simpa [orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2,weight] using hQJet t z 0
  let P := fun x : Space × ℝ => Q x t
  let f := fun x : Space × ℝ => W x t
  have hProductCont : Continuous (fun z : transverseLabelAngleRegion ℓ =>
      (q t)⁻¹ • orderedWordJet transverseLabelAngleAxis (fun x => P x (f x)) (z:Space × ℝ) m) := by
    change Continuous (fun z : transverseLabelAngleRegion ℓ =>
      (q t)⁻¹ • orderedWordJet transverseLabelAngleAxis (fun x => Q x t (W x t)) (z:Space × ℝ) m)
    rw [← hMatch]
    exact hJetCont
  let evP := ContinuousMap.evalCLM ℝ (M := E →L[ℝ] F) t
  let evF := ContinuousMap.evalCLM ℝ (M := E) t
  have hPs : ContDiffOn ℝ ∞ P O := by
    change ContDiffOn ℝ ∞ (evP ∘ Q) O
    exact evP.contDiff.comp_contDiffOn hQ
  have hfs : ContDiffOn ℝ ∞ f O := by
    change ContDiffOn ℝ ∞ (evF ∘ W) O
    exact evF.contDiff.comp_contDiffOn hW
  have h₂ (j : ℕ) : MemLp (WJet j t) 2 ν₂ ∧ lpNorm (WJet j t) 2 ν₂ ≤ HW*weight j A rW :=
    ⟨(hBudget j t).1,(le_add_of_nonneg_right lpNorm_nonneg).trans (hBudget j t).2.2⟩
  have hTop (j : ℕ) : MemLp (WJet j t) ∞ νTop ∧ lpNorm (WJet j t) ∞ νTop ≤ HW*weight j A rW :=
    ⟨(hBudget j t).2.1,(le_add_of_nonneg_left lpNorm_nonneg).trans (hBudget j t).2.2⟩
  have h₂U := memLp_and_lpNorm_smul_orderedWordJet_clm_apply_le_weight (ν := ν₂) (p := 2)
    (by norm_num) hO Subtype.val hLabel transverseLabelAngleAxis P f (q t)⁻¹
    hPs hfs hA hCQ hHW hrQ hrW hQ₀ (fun j _ z => hQJet t z j) h₂ m
    hProductCont.aestronglyMeasurable
  have hTopU := memLp_and_lpNorm_smul_orderedWordJet_clm_apply_le_weight (ν := νTop) (p := ∞)
    le_top hO Subtype.val hLabel transverseLabelAngleAxis P f (q t)⁻¹
    hPs hfs hA hCQ hHW hrQ hrW hQ₀ (fun j _ z => hQJet t z j) hTop m
    hProductCont.aestronglyMeasurable
  rw [hMatch]
  refine ⟨h₂U.1,hTopU.1,(add_le_add h₂U.2 hTopU.2).trans_eq ?_⟩
  ring

end ChaplyginBlowup.Ray
