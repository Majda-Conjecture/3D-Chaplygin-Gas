import ChaplyginBlowup.TimeAnchoredBilinearJetRate
import ChaplyginBlowup.TimeTraceBilinearApplication
import ChaplyginBlowup.LinearEvolutionPropagatorTrace
import ChaplyginBlowup.TransverseParameterCarleman

/-! Use the common relative propagator on the differentiated homogeneous
equation. The binomial forcing is controlled on the same closed trace. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup ChaplyginBlowup.TimeSobolev ChaplyginBlowup.DerivativeWeight

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem evaluate_iteratedTraceDerivative {T : ℝ} {S : Set D}
    (hS : UniqueDiffOn ℝ S) {x : D} (hx : x ∈ S)
    (F : D → Trace T E) (hF : ContDiffOn ℝ ∞ F S)
    (m : ℕ) (v : Fin m → D) (t : Icc (0:ℝ) T) :
    (iteratedFDerivWithin ℝ m F S x v) t =
      iteratedFDerivWithin ℝ m (fun y => F y t) S x v := by
  let ev : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  have h := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin m => D) E => L v)
    (ev.iteratedFDerivWithin_comp_left (hF x hx) hS hx
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
  exact h.symm

set_option maxHeartbeats 17500000 in
/-- Propagate the spatial Carleman bounds of the homogeneous column at a
fixed label. The input is the pointwise-in-time derivative budget of the
actual generator; the time trace is differentiated within the same slab. -/
theorem homogeneous_labelJet_le_weight
    {T : ℝ} {hT : 0 ≤ T} {S : Set D} (hS : UniqueDiffOn ℝ S)
    {x : D} (hx : x ∈ S)
    (A : D → Trace T (E →L[ℝ] E)) (W : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A S) (hW : ContDiffOn ℝ ∞ W S)
    (a₀ : E) (hStart : ∀ y ∈ S, W y (leftEndpoint hT) = a₀)
    (hRate : ∀ y ∈ S, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT (W y)) (A y t (W y t)) (Icc 0 T) (t:ℝ))
    {Aₓ : Trace T (E →L[ℝ] E)} (hAx : A x = Aₓ)
    (U : Evolution T hT Aₓ) (g : Trace T ℝ) (hg : ∀ t, 0 < g t)
    (hg₀ : g (leftEndpoint hT) = 1) {C B a r : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a) (hr : 0 < r)
    (hProp : ∀ (s t : Icc (0:ℝ) T), s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s)
    (hGen : ∀ j, 0 < j → ∀ t : Icc (0:ℝ) T,
      ‖iteratedFDerivWithin ℝ j (fun y => A y t) S x‖ ≤ B*weight j a r) :
    let K := C*(1+T)
    ∀ (m : ℕ) (t : Icc (0:ℝ) T),
      ‖iteratedFDerivWithin ℝ m (fun y => W y t) S x‖ ≤
        g t*(2*K*‖a₀‖*weight m a (2*r*(1+K*B))) := by
  subst Aₓ
  intro K
  let I := Icc (0:ℝ) T
  let s₀ := leftEndpoint hT
  let wJet (m : ℕ) (t : I) := iteratedFDerivWithin ℝ m (fun y => W y t) S x
  let u (m : ℕ) := sSup (range (fun t : I => ‖wJet m t‖/g t))
  have hK : 0 ≤ K := mul_nonneg hC (by linarith)
  have hOrd (m : ℕ) : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  let ev (t : I) : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  have hEval (t : I) : ‖ev t‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖f t‖ ≤ 1*‖f‖
    simpa only [one_mul] using f.norm_coe_le_norm t
  let gi : Trace T ℝ := ⟨fun t => (g t)⁻¹,g.continuous.inv₀ (fun t => (hg t).ne')⟩
  have huBound (m : ℕ) : BddAbove (range (fun t : I => ‖wJet m t‖/g t)) := by
    refine ⟨‖iteratedFDerivWithin ℝ m W S x‖*‖gi‖,?_⟩
    rintro _ ⟨t,rfl⟩
    have hw : ‖wJet m t‖ ≤ ‖iteratedFDerivWithin ℝ m W S x‖ :=
      ((ev t).norm_iteratedFDerivWithin_comp_left (hW x hx) hS hx (hOrd m)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hEval t) (norm_nonneg _))
    have hi : (g t)⁻¹ ≤ ‖gi‖ := by
      simpa only [gi,ContinuousMap.coe_mk,Real.norm_of_nonneg (inv_nonneg.mpr (hg t).le)]
        using gi.norm_coe_le_norm t
    change ‖wJet m t‖/g t ≤ _
    rw [div_eq_mul_inv]
    exact mul_le_mul hw hi (inv_nonneg.mpr (hg t).le) (norm_nonneg _)
  have hU (m : ℕ) (t : I) : ‖wJet m t‖/g t ≤ u m :=
    le_csSup (huBound m) (mem_range_self t)
  have hu (m : ℕ) : 0 ≤ u m :=
    (div_nonneg (norm_nonneg _) (hg s₀).le).trans (hU m s₀)
  have hSlice (m : ℕ) (t : I) : ‖wJet m t‖ ≤ u m*g t :=
    (div_le_iff₀ (hg t)).mp (hU m t)
  let L : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E).flip
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro M
    rw [show L M = M by ext z; rfl,one_mul]
  let F (y : D) := traceClmApply T (A y-A x) (W y)
  have hF : ContDiffOn ℝ ∞ F S := by
    have h := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := Trace T (E →L[ℝ] E)) (F := Trace T E →L[ℝ] Trace T E) (traceClmApply T)
    exact (h.comp_contDiffOn (hA.sub contDiffOn_const)).clm_apply hW
  let total (m : ℕ) :=
    B*(∑ j ∈ range m, (m.choose (j+1):ℝ)*weight (j+1) a r*u (m-(j+1)))
  have hTotal (m : ℕ) : 0 ≤ total m := by
    apply mul_nonneg hB (Finset.sum_nonneg fun j _ => ?_)
    have h := hu (m-(j+1))
    unfold weight
    positivity
  have hForce (m : ℕ) (t : I) :
      ‖iteratedFDerivWithin ℝ m (fun y => F y t) S x‖ ≤ total m*g t := by
    have hA' : ContDiffOn ℝ ∞ (fun y => A y t) S := by
      let evA : Trace T (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousMap.evalCLM ℝ t
      change ContDiffOn ℝ ∞ (⇑evA ∘ A) S
      exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := Trace T (E →L[ℝ] E)) (F := E →L[ℝ] E) evA).comp_contDiffOn hA
    have hW' : ContDiffOn ℝ ∞ (fun y => W y t) S := (ev t).contDiff.comp_contDiffOn hW
    have h := norm_iteratedFDerivWithin_bilinear_sub_const_le L hL hS hx hA' hW' m
    change ‖iteratedFDerivWithin ℝ m (fun y => F y t) S x‖ ≤ _ at h
    refine h.trans ?_
    dsimp only [total]
    rw [mul_comm B _,mul_assoc,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hCoef : ‖iteratedFDerivWithin ℝ (j+1) (fun y => A y t) S x‖ ≤ B*weight (j+1) a r :=
      hGen _ (Nat.succ_pos _) t
    have hLower := hSlice (m-(j+1)) t
    calc
      _ ≤ (m.choose (j+1):ℝ)*(B*weight (j+1) a r)*(u (m-(j+1))*g t) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hCoef (Nat.cast_nonneg _)) hLower
          (norm_nonneg _) (by unfold weight; positivity)
      _ = _ := by ring
  have hData (m : ℕ) : ‖iteratedFDerivWithin ℝ m (fun _ : D => a₀) S x‖ ≤ ‖a₀‖*weight m a r := by
    cases m with
    | zero => simp [norm_iteratedFDerivWithin_zero,weight]
    | succ m => rw [iteratedFDerivWithin_succ_const,Pi.zero_apply,norm_zero]; unfold weight; positivity
  have hRec (m : ℕ) : u m ≤ K*(‖a₀‖*weight m a r+total m) := by
    apply csSup_le ⟨_,mem_range_self s₀⟩
    rintro _ ⟨t,rfl⟩
    change ‖wJet m t‖/g t ≤ _
    apply (div_le_iff₀ (hg t)).mpr
    apply ContinuousMultilinearMap.opNorm_le_bound
    · exact mul_nonneg (mul_nonneg hK (add_nonneg
        (by unfold weight; positivity) (hTotal m))) (hg t).le
    intro v
    let p := iteratedFDerivWithin ℝ m W S x v
    let f := iteratedFDerivWithin ℝ m F S x v
    let b := iteratedFDerivWithin ℝ m (fun _ : D => a₀) S x v
    let e := ∏ i, ‖v i‖
    have he : 0 ≤ e := Finset.prod_nonneg (fun i _ => norm_nonneg (v i))
    have hJet := closedTrace_iteratedFDerivWithin_of_anchored_bilinearRate hT s₀ hS
      (traceClmApply T) A (fun _ => a₀) (fun _ => (0:Trace T E)) W hA contDiffOn_const
      contDiffOn_const hW hStart (fun y hy t' => by
        simpa only [traceClmApply_apply,ContinuousMap.add_apply,ContinuousMap.zero_apply,add_zero]
          using hRate y hy t') hx m v
    have hRate' (t' : I) :
        HasDerivWithinAt (traceExtension hT p) (A x t' (p t')+f t') (Icc 0 T) (t':ℝ) := by
      simpa only [p,f,F,add_zero,traceClmApply_apply,ContinuousMap.add_apply] using hJet.2 t'
    have hp0 : traceExtension hT p 0 = b := by
      change traceExtension hT p (s₀:ℝ) = b
      simpa only [traceExtension,projIcc_of_mem hT s₀.property,Subtype.coe_eta,p,b] using hJet.1
    have hFv (s : I) : ‖f s‖ ≤ (total m*e)*g s := by
      change ‖(iteratedFDerivWithin ℝ m F S x v) s‖ ≤ _
      rw [evaluate_iteratedTraceDerivative hS hx F hF m v s]
      exact ((iteratedFDerivWithin ℝ m (fun y => F y s) S x).le_opNorm v).trans
        ((mul_le_mul_of_nonneg_right (hForce m s) he).trans_eq (by ring))
    have hSol := U.solution_unique f b (traceExtension hT p) (fun s => by
      simpa only [traceExtension,projIcc_of_mem hT s.property,Subtype.coe_eta] using hRate' s) hp0 t
    have hsol : p t = U.solution f b t := by
      simpa only [traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta] using hSol
    have hNow := U.solution_profile_bound f b g hg hg₀ C (total m*e) hC
      (fun t' s hs => hProp s t' hs) hFv t
    have hBv : ‖b‖ ≤ (‖a₀‖*weight m a r)*e :=
      ((iteratedFDerivWithin ℝ m (fun _ : D => a₀) S x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hData m) he)
    have hTime : (t:ℝ) ≤ 1+T := t.property.2.trans (le_add_of_nonneg_left zero_le_one)
    have hOne : 1 ≤ 1+T := le_add_of_nonneg_right hT
    have hInit : ‖a₀‖*weight m a r ≤ (1+T)*(‖a₀‖*weight m a r) :=
      le_mul_of_one_le_left (by unfold weight; positivity) hOne
    change ‖wJet m t v‖ ≤ _
    rw [← evaluate_iteratedTraceDerivative hS hx W hW m v t,hsol]
    calc
      _ ≤ C*g t*(‖b‖+(t:ℝ)*(total m*e)) := hNow
      _ ≤ C*g t*((‖a₀‖*weight m a r)*e+(1+T)*(total m*e)) :=
        mul_le_mul_of_nonneg_left (add_le_add hBv
          (mul_le_mul_of_nonneg_right hTime (mul_nonneg (hTotal m) he)))
          (mul_nonneg hC (hg t).le)
      _ ≤ C*g t*(((1+T)*(‖a₀‖*weight m a r))*e+(1+T)*(total m*e)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hInit he) le_rfl)
          (mul_nonneg hC (hg t).le)
      _ = _ := by dsimp only [K,e]; ring
  have hCarleman := Ray.transverseParameterCarleman_of_leibniz hK hB (norm_nonneg a₀) ha hr u hRec
  intro m t
  exact (hSlice m t).trans ((mul_le_mul_of_nonneg_right (hCarleman m) (hg t).le).trans_eq (mul_comm _ _))

end EulerLinearDuhamel.Evolution
