import ChaplyginBlowup.SymmetricSlabSmoothSource
import ChaplyginBlowup.SlabLinearJetEquation
import ChaplyginBlowup.SpatialWeakCoordinateWords

/-! The zero-data strong solution of a symmetric equation with all
spatial orders has its actual differentiated right-hand side as its
closed-time derivative at every spatial order. -/

noncomputable section

open Set Finset
open scoped Topology

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic Seed TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "H" => HilbertSpatialL2 E
local notation "Op" => (H →L[ℝ] H)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 17000000 in
set_option synthInstance.maxSize 256 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_smoothZeroData_with_actual_timeTraces {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T E)
    (A : ℝ → Fin 3 → List Space → Op) (B : ℝ → List Space → Op)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i) (hB₀ : ∀ t, B t [] = S.lower t)
    (hAc : ∀ i l, ContinuousOn (fun t => A t i l) (Icc 0 T))
    (hBc : ∀ l, ContinuousOn (fun t => B t l) (Icc 0 T))
    (hA : ∀ t i l e {u v}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (A t i l u) (A t i l v+A t i (e::l) u))
    (hB : ∀ t l e {u v}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (B t l u) (B t l v+B t (e::l) u))
    (F : Word → Trace T H) (hF : ∀ t j i, IsSpatialWeakDerivative (axis i) (F j t) (F (i::j) t)) :
    ∃ U D : Word → Trace T H,
      (∀ j, U j (leftEndpoint hT) = 0) ∧
      (∀ t j i, IsSpatialWeakDerivative (axis i) (U j t) (U (i::j) t)) ∧
      (∀ t j i, IsSpatialWeakDerivative (axis i) (D j t) (D (i::j) t)) ∧
      (∀ j (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (U j)) (D j t) (Icc 0 T) t) ∧
      ∀ t : Icc (0:ℝ) T, D [] t = (∑ i, S.principalOperator t i (U [i] t))+S.lower t (U [] t)+F [] t := by
  let I := Icc (0:ℝ) T
  let AP (i : Fin 3) (l : Word) : Trace T Op :=
    ⟨fun t => A t i (l.map axis),continuousOn_iff_continuous_domRestrict.mp (hAc i _)⟩
  let BP (l : Word) : Trace T Op :=
    ⟨fun t => B t (l.map axis),continuousOn_iff_continuous_domRestrict.mp (hBc _)⟩
  let FP (l : List Space) := traceExtension hT (coordinateJetEvaluation l F)
  have hFp (j : Word) (t : I) : FP (j.map axis) t = F j t := by
    simp only [FP,traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta,
      coordinateJetEvaluation_map_axis]
  have hFc : ContinuousOn (FP []) I :=
    (((coordinateJetEvaluation [] F).continuous).comp continuous_projIcc).continuousOn
  have hFw (t : ℝ) (ht : t ∈ I) (l : List Space) (e : Space) :
      IsSpatialWeakDerivative e (FP l t) (FP (e::l) t) := by
    simp only [FP,traceExtension,projIcc_of_mem hT ht,coordinateJetEvaluation_trace_apply]
    exact coordinateJetEvaluation_weakDerivative (fun j => F j ⟨t,ht⟩) (hF ⟨t,ht⟩) l e
  let M (g : ℝ → ℝ) := sSup (g '' I)
  have hMax {g : ℝ → ℝ} (hg : ContinuousOn g I) (t : ℝ) (ht : t ∈ I) : g t ≤ M g :=
    le_csSup (isCompact_Icc.image_of_continuousOn hg).bddAbove ⟨t,ht,rfl⟩
  have hZero : (0:ℝ) ∈ I := ⟨le_rfl,hT⟩
  let a (i : Fin 3) (m : ℕ) :=
    coordinateWordSum (fun l : Word => M (fun t => ‖A t i (l.map axis)‖)) m
  let b (m : ℕ) := coordinateWordSum (fun l : Word => M (fun t => ‖B t (l.map axis)‖)) m
  let f (m : ℕ) := coordinateWordSum (fun l : Word => M (fun t => ‖FP (l.map axis) t‖)) m
  let nrm : Op → ℝ := fun x => ‖x‖
  have hNorm : Continuous nrm := continuous_norm (E := Op)
  have hAnorm (i : Fin 3) (l : Word) : ContinuousOn (fun t => ‖A t i (l.map axis)‖) I := by
    change ContinuousOn (nrm ∘ (fun t => A t i (l.map axis))) I
    exact hNorm.comp_continuousOn (hAc i (l.map axis))
  have hBnorm (l : Word) : ContinuousOn (fun t => ‖B t (l.map axis)‖) I := by
    change ContinuousOn (nrm ∘ (fun t => B t (l.map axis))) I
    exact hNorm.comp_continuousOn (hBc (l.map axis))
  have hFnorm (l : Word) : ContinuousOn (fun t => ‖FP (l.map axis) t‖) I :=
    (((coordinateJetEvaluation (l.map axis) F).continuous).comp continuous_projIcc).norm.continuousOn
  have ha : ∀ i m, 0 ≤ a i m := fun i m => sum_nonneg fun j _ =>
    (norm_nonneg (A 0 i ((List.ofFn j).map axis))).trans (hMax (hAnorm i (List.ofFn j)) 0 hZero)
  have hb : ∀ m, 0 ≤ b m := fun m => sum_nonneg fun j _ =>
    (norm_nonneg (B 0 ((List.ofFn j).map axis))).trans (hMax (hBnorm (List.ofFn j)) 0 hZero)
  have hf : ∀ m, 0 ≤ f m := fun m => sum_nonneg fun j _ =>
    (norm_nonneg (FP ((List.ofFn j).map axis) 0)).trans (hMax (hFnorm (List.ofFn j)) 0 hZero)
  have hnA (t : ℝ) (ht : t ∈ I) (i : Fin 3) (m : ℕ) :
      coordinateWordSum (fun l : Word => ‖A t i (l.map axis)‖) m ≤ a i m :=
    sum_le_sum fun q _ => hMax (hAnorm i (List.ofFn q)) t ht
  have hnB (t : ℝ) (ht : t ∈ I) (m : ℕ) :
      coordinateWordSum (fun l : Word => ‖B t (l.map axis)‖) m ≤ b m :=
    sum_le_sum fun q _ => hMax (hBnorm (List.ofFn q)) t ht
  have hnF (t : ℝ) (ht : t ∈ I) (m : ℕ) :
      coordinateWordSum (fun l : Word => ‖FP (l.map axis) t‖) m ≤ f m :=
    sum_le_sum fun q _ => hMax (hFnorm (List.ofFn q)) t ht
  obtain ⟨_,U,_,_,_,hU₀,hUw,hUt,_⟩ := S.exists_symmetricSlab_smoothSource hT A B hA₀ hB₀
    (fun t _ i j e => hA t i j e) (fun t _ j e => hB t j e) FP hFc hFw
    (fun _ => 0) (by intro _ _ φ; simp) a b f ha hb hf hnA hnB hnF
  let D := slabLinearJetRhs AP BP F U
  have hAw (t : I) (i : Fin 3) (j : Word) (d : Fin 3) {u v : H} (h : IsSpatialWeakDerivative (axis d) u v) :
      IsSpatialWeakDerivative (axis d) (AP i j t u) (AP i (d::j) t u+AP i j t v) := by
    rw [add_comm]
    exact hA t i (j.map axis) (axis d) h
  have hBw (t : I) (j : Word) (d : Fin 3) {u v : H} (h : IsSpatialWeakDerivative (axis d) u v) :
      IsSpatialWeakDerivative (axis d) (BP j t u) (BP (d::j) t u+BP j t v) := by
    rw [add_comm]
    exact hB t (j.map axis) (axis d) h
  have hD (t : I) : D [] t = (∑ i, S.principalOperator t i (U [i] t))+S.lower t (U [] t)+F [] t := by
    simp only [D,slabLinearJetRhs_nil,AP,BP,ContinuousMap.coe_mk,List.map_nil,hA₀,hB₀]
  refine ⟨U,D,hU₀,hUw,fun t l i => slabLinearJetRhs_weakDerivative AP BP F U hAw hBw hF hUw t l i,
    hasDerivWithinAt_slabLinearJets hT AP BP F U hAw hBw hF hUw ?_,hD⟩
  intro t
  have hf₀ := hFp [] t
  simp only [List.map_nil] at hf₀
  rw [← slabLinearJetRhs_nil AP BP F U t]
  change HasDerivWithinAt (traceExtension hT (U [])) (D [] t) I t
  rw [hD t]
  simpa only [hf₀] using hUt t

end ChaplyginBlowup.SymmetricSlabCoefficients
