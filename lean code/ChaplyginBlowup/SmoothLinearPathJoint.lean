import ChaplyginBlowup.SmoothParticleFlowJoint

/-! Recover joint regularity for the actual linear transport integral.
The particle-flow proof supplies the same time and space derivative
argument. The spatial chain rule here is applied to operator evaluation. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Pointwise

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
attribute [local instance 1001] NormedAddCommGroup.toSeminormedAddCommGroup PseudoMetricSpace.toUniformSpace UniformSpace.toTopologicalSpace NormedSpace.toModule

namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral EulerContinuousPathCalculus Sobolev

private theorem smooth_iteratedFDerivWithin {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → V} (hf : ContDiffOn ℝ ∞ f S) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ n f S) S := by
  induction n with
  | zero =>
    rw [iteratedFDerivWithin_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hf
  | succ n ih =>
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm
      |>.toContinuousLinearEquiv.contDiff.comp_contDiffOn (ih.fderivWithin hS (m := ∞) (by simp))

set_option maxHeartbeats 9300000 in
theorem contDiffOn_spatialSliceJets_of_closedSlab {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} (hT : 0 < T) {f : ℝ × E → V}
    (hf : ContDiffOn ℝ ∞ f (Icc (0:ℝ) T ×ˢ (univ : Set E))) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => iteratedFDeriv ℝ n (fun x => f (z.1,x)) z.2)
      (Icc (0:ℝ) T ×ˢ (univ : Set E)) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set E)
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := V) (fun _ : Fin n => inr ℝ ℝ E)
  apply (L.contDiff.comp_contDiffOn
    (smooth_iteratedFDerivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hf n)).congr
  rintro ⟨t,x⟩ hz
  let a : ℝ × E := (t,0)
  let A := (fun z : ℝ × E => a+z) ⁻¹' S
  let J := inr ℝ ℝ E
  have hA : A = Icc (-t) (T-t) ×ˢ (univ : Set E) := by
    ext z
    rcases z with ⟨s,y⟩
    change ((t+s,y) : ℝ × E) ∈ S ↔ (s,y) ∈ Icc (-t) (T-t) ×ˢ (univ : Set E)
    simp only [S,mem_prod,mem_univ,and_true,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hPre : J ⁻¹' A = univ := by
    ext y
    change a+J y ∈ S ↔ y ∈ (univ : Set E)
    simp [a,J,S,hz.1]
  have hAS : a +ᵥ A = S := by
    change (fun z : ℝ × E => a+z) '' ((fun z : ℝ × E => a+z) ⁻¹' S) = S
    exact image_preimage_eq _ (fun y => ⟨y-a,by abel⟩)
  have hDA : UniqueDiffOn ℝ A := hA.symm ▸
    (uniqueDiffOn_Icc (show -t < T-t by linarith)).prod uniqueDiffOn_univ
  have hDJ : UniqueDiffOn ℝ (J ⁻¹' A) := hPre.symm ▸ uniqueDiffOn_univ
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × E => f (a+z)) A :=
    hf.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun _ hz => hz)
  have hx : J x ∈ A := by
    change x ∈ J ⁻¹' A
    rw [hPre]
    exact mem_univ _
  have h := J.iteratedFDerivWithin_comp_right hc hDA hDJ hx
    (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) n)
  have hComp : (fun z : ℝ × E => f (a+z)) ∘ J = fun y : E => f (t,y) := by
    funext y
    change f (a+J y) = f (t,y)
    simp [a,J]
  rw [hPre,iteratedFDerivWithin_univ,iteratedFDerivWithin_comp_add_left,hAS,hComp] at h
  simpa only [L,J,a,S,Function.comp_apply,ContinuousMultilinearMap.compContinuousLinearMapL_apply,
    inr_apply,Prod.mk_add_mk,add_zero,zero_add] using h

set_option maxHeartbeats 24000000 in
theorem smoothLinearPath_contDiffOn {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {T : ℝ} (hT : 0 < T) {B : E → Trace T (V →L[ℝ] V)} {P F : E → Trace T V}
    {G : E → V} (hG : ContDiff ℝ ∞ G)
    (hB : ContDiff ℝ ∞ B) (hP : ContDiff ℝ ∞ P) (hF : ContDiff ℝ ∞ F)
    (hEq : ∀ a, P a = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) (G a)+
      integral T hT.le (multiplier (B a) (P a)+F a)) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set E)
    let b (z : ℝ × E) := traceExtension hT.le (B z.2) z.1
    let f (z : ℝ × E) := traceExtension hT.le (F z.2) z.1
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ f S →
    ContDiffOn ℝ ∞ (fun z : ℝ × E => traceExtension hT.le (P z.2) z.1) S := by
  intro S b f hb₀ hf₀
  have hb (j : ℕ) := contDiffOn_spatialSliceJets_of_closedSlab hT hb₀ j
  have hf (j : ℕ) := contDiffOn_spatialSliceJets_of_closedSlab hT hf₀ j
  let X (t : ℝ) (x : E) := traceExtension hT.le (P x) t
  let R (x : E) := multiplier (B x) (P x)+F x
  let D (j : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ j (fun x => traceExtension hT.le (R x) z.1) z.2
  let J (j : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ j (X z.1) z.2
  have hR : ContDiff ℝ ∞ R := by
    change ContDiff ℝ ∞ (fun x : E => multiplier (B x) (P x)+F x)
    simpa only [Function.comp_apply,coefficientMap_apply] using
      (((coefficientMap (K := Icc (0:ℝ) T) (E := V) (F := V)).contDiff.comp hB).clm_apply hP).add hF
  have hJ := spatialPathIntegralJets_hasDerivWithinAt hT.le hP hR hG hEq
  have hXt (t : ℝ) : ContDiff ℝ ∞ (X t) := by
    let ev : Trace T V →L[ℝ] V := ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)
    have hEval : X t = ev ∘ P := rfl
    rw [hEval]
    exact ev.contDiff.comp hP
  refine contDiffOn_timeSpace_of_spatialJet_equations hT X D hXt
    (fun j => (hJ j).1.continuousOn) (fun j => (hJ j).2.1.continuousOn) (fun j => (hJ j).2.2) ?_
  intro m ih j
  let W := (V →L[ℝ] V) × V
  let eval (w : W) := w.1 w.2
  let Y (z : ℝ × E) : W := (b z,X z.1 z.2)
  let JY (n : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2
  have heval : ContDiff ℝ ∞ eval := contDiff_fst.clm_apply contDiff_snd
  have hBt (t : ℝ) : ContDiff ℝ ∞ (fun x => b (t,x)) := by
    let ev : Trace T (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
      ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)
    have hEval : (fun x : E => b (t,x)) = ev ∘ B := rfl
    rw [hEval]
    exact ev.contDiff.comp hB
  have hFt (t : ℝ) : ContDiff ℝ ∞ (fun x => f (t,x)) := by
    let ev : Trace T V →L[ℝ] V := ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)
    have hEval : (fun x : E => f (t,x)) = ev ∘ F := rfl
    rw [hEval]
    exact ev.contDiff.comp hF
  have hYt (t : ℝ) : ContDiff ℝ ∞ (fun x => Y (t,x)) := (hBt t).prodMk (hXt t)
  have hY (n : ℕ) : ContDiffOn ℝ m (JY n) S := by
    let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) (V →L[ℝ] V) V
    apply (L.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (((hb n).of_le
        (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) m)).prodMk (ih n))).congr
    intro z _
    exact iteratedFDeriv_prodMk (hBt z.1).contDiffAt (hXt z.1).contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) n)
  let ev₀ : (E [×0]→L[ℝ] W) →L[ℝ] W :=
    (ContinuousLinearMap.id ℝ (E [×0]→L[ℝ] W)).flipMultilinear (fun i : Fin 0 => i.elim0)
  have hY₀ : Y = ev₀ ∘ JY 0 := by
    funext z
    exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := fun x : E => Y (z.1,x))
      (x := z.2) (fun i : Fin 0 => i.elim0)).symm
  have hYreg : ContDiffOn ℝ m Y S := by
    rw [hY₀]
    exact ev₀.contDiff.comp_contDiffOn (hY 0)
  let A (c : OrderedFinpartition j) := c.compAlongOrderedFinpartitionL ℝ E W V
  let K (c : OrderedFinpartition j) (z : ℝ × E) := iteratedFDeriv ℝ c.length eval (Y z)
  let L (c : OrderedFinpartition j) (z : ℝ × E) :=
    A c (K c z) (fun i => JY (c.partSize i) z)
  have hTerm (c : OrderedFinpartition j) : ContDiffOn ℝ m (L c) S := by
    have hK₀ : ContDiff ℝ ∞ (iteratedFDeriv ℝ c.length eval) := contDiffOn_univ.mp (by
      simpa only [iteratedFDerivWithin_univ] using
        smooth_iteratedFDerivWithin uniqueDiffOn_univ heval.contDiffOn c.length)
    have hK : ContDiffOn ℝ m (K c) S := (hK₀.of_le
      (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) m)).comp_contDiffOn hYreg
    exact ((A c).analyticOnNhd_uncurry_of_multilinear (s := univ)).contDiff.comp_contDiffOn
      (hK.prodMk (contDiffOn_pi.mpr fun i => hY (c.partSize i)))
  have hSum : ContDiffOn ℝ m
      (fun z : ℝ × E => ∑ c : OrderedFinpartition j, L c z) S :=
    ContDiffOn.sum (fun c _ => hTerm c)
  refine (hSum.add ((hf j).of_le
    (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) m))).congr ?_
  intro z _
  have ht : (fun x => traceExtension hT.le (R x) z.1) =
      eval ∘ (fun x => Y (z.1,x)) + fun x => f (z.1,x) := by
    funext x
    simp only [R,traceExtension,ContinuousMap.add_apply,multiplier_apply,Pi.add_apply,
      eval,Y,X,b,f,Function.comp_apply]
  change iteratedFDeriv ℝ j (fun x => traceExtension hT.le (R x) z.1) z.2 = _
  rw [ht,iteratedFDeriv_add
      ((heval.comp (hYt z.1)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) j))
      ((hFt z.1).of_le
        (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) j)),
    Pi.add_apply,iteratedFDeriv_comp heval.contDiffAt (hYt z.1).contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) j)] <;> rfl

end ChaplyginBlowup
