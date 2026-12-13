import ChaplyginBlowup.LinearPathParameters
import ChaplyginBlowup.ParticleSpatialComposition
import ChaplyginBlowup.ParticleJointDerivative
import ChaplyginBlowup.CylindricalJets
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free

/-! Spatial differentiations of a linear path equation commute with
the time integral. For smooth physical coefficients this recovers
joint smoothness of the Volterra solution on the whole closed slab. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

open Acoustic TimeSobolev EulerContinuousTimeIntegral EulerContinuousPathCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def pathLabelJet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List X) (f : ℝ × X → V) (z : ℝ × X) : V :=
  orderedDerivative l (fun x => f (z.1,x)) z.2

private theorem labelJet_eval {T : ℝ} (hT : 0 ≤ T) {P : X → Trace T E}
    (hP : ContDiff ℝ ∞ P) (l : List X) (z : (ℝ × X)) :
    pathLabelJet l (fun y => traceExtension hT (P y.2) y.1) z =
      traceExtension hT (orderedDerivative l P z.2) z.1 := by
  let L : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ (projIcc 0 T hT z.1)
  change orderedDerivative l (L ∘ P) z.2 = L (orderedDerivative l P z.2)
  exact orderedDerivative_map isOpen_univ l L hP.contDiffOn (mem_univ _)

private theorem labelJet_eval_continuous {T : ℝ} (hT : 0 ≤ T) {P : X → Trace T E}
    (hP : ContDiff ℝ ∞ P) (l : List X) :
    Continuous (pathLabelJet l (fun z => traceExtension hT (P z.2) z.1)) := by
  rw [show pathLabelJet l (fun z => traceExtension hT (P z.2) z.1) =
    (fun z => traceExtension hT (orderedDerivative l P z.2) z.1) from funext (labelJet_eval hT hP l)]
  have h := (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hP.contDiffOn)).continuous
  exact (h.comp continuous_snd).eval (continuous_projIcc.comp continuous_fst)

set_option maxHeartbeats 16800000 in
theorem linearPathSolution_labelJet_smoothOn [FiniteDimensional ℝ X] {T : ℝ} (hT : 0 < T)
    {u₀ : X → E} (h₀ : ContDiff ℝ ∞ u₀)
    {B : X → Trace T (E →L[ℝ] E)} {F : X → Trace T E}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set X)
    let L (z : (ℝ × X)) := traceExtension hT.le (B z.2) z.1
    let G (z : (ℝ × X)) := traceExtension hT.le (F z.2) z.1
    ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ G S →
      ∀ l, ContDiffOn ℝ ∞ (pathLabelJet l (fun z =>
        traceExtension hT.le (linearPathSolution hT.le (B z.2) (F z.2) (u₀ z.2)) z.1)) S := by
  intro I S L G hL hG
  let U (x : X) := linearPathSolution hT.le (B x) (F x) (u₀ x)
  have hU : ContDiff ℝ ∞ U := contDiffOn_univ.mp
    (linearPathSolution_contDiffOn hT.le hB.contDiffOn hF.contDiffOn h₀.contDiffOn)
  let V (x : X) := multiplier (B x) (U x)+F x
  have hV : ContDiff ℝ ∞ V := ((contDiff_multiplier B hB).clm_apply hU).add hF
  let u (z : (ℝ × X)) := traceExtension hT.le (U z.2) z.1
  let v (z : (ℝ × X)) := traceExtension hT.le (V z.2) z.1
  let P (l : List X) := pathLabelJet l u
  let Q (l : List X) := pathLabelJet l v
  have hP (l : List X) : Continuous (P l) := labelJet_eval_continuous hT.le hU l
  have hQ (l : List X) : Continuous (Q l) := labelJet_eval_continuous hT.le hV l
  have hSlab : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hPJ (l : List X) (t : ℝ) (ht : t ∈ I) (x : X) :
      HasDerivWithinAt (fun s => P l (s,x)) (Q l (t,x)) I t := by
    let C := ContinuousLinearMap.const ℝ I (M := E)
    let A := integral T hT.le (E := E)
    have hEq : U = fun a => C (u₀ a)+A (V a) := funext fun a =>
      linearPathSolution_eq_integral hT.le (B a) (F a) (u₀ a)
    have he : orderedDerivative l U x = C (orderedDerivative l u₀ x)+A (orderedDerivative l V x) := by
      rw [hEq]
      exact (orderedDerivative_add isOpen_univ l (C.contDiff.comp h₀).contDiffOn
        (A.contDiff.comp hV).contDiffOn (mem_univ x)).trans (congrArg₂ (·+·)
          (orderedDerivative_map isOpen_univ l C h₀.contDiffOn (mem_univ x))
          (orderedDerivative_map isOpen_univ l A hV.contDiffOn (mem_univ x)))
    have hp : (fun s => P l (s,x)) = fun s => traceExtension hT.le (orderedDerivative l U x) s :=
      funext fun s => labelJet_eval hT.le hU l (s,x)
    have hq : Q l (t,x) = traceExtension hT.le (orderedDerivative l V x) t :=
      labelJet_eval hT.le hV l (t,x)
    rw [hp,hq,he]
    change HasDerivWithinAt (fun r => orderedDerivative l u₀ x+
      traceExtension hT.le (A (orderedDerivative l V x)) r)
      ((orderedDerivative l V x) (projIcc 0 T hT.le t)) I t
    rw [projIcc_of_mem hT.le ht]
    exact (integral_hasDerivWithinAt T hT.le (orderedDerivative l V x) ⟨t,ht⟩).const_add _
  have hUs (t : ℝ) : ContDiff ℝ ∞ (fun x => u (t,x)) := by
    let C : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)
    change ContDiff ℝ ∞ (C ∘ U)
    exact C.contDiff.comp (f := U) hU
  let ι := Fin (Module.finrank ℝ X)
  let e : Module.Basis ι ℝ X := Module.finBasis ℝ X
  let C (i : ι) : X →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
  let D (l : List X) (z : ℝ × X) :=
    ∑ i : ι, (C i).smulRight (P (e i::l) z)
  have hDx (l : List X) (t : ℝ) (x : X) :
      HasFDerivAt (fun y => P l (t,y)) (D l (t,x)) x := by
    have hSmooth : ContDiff ℝ ∞ (fun y => P l (t,y)) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hUs t).contDiffOn)
    have hs := hSmooth.differentiable (by simp) x
    have he : fderiv ℝ (fun y => P l (t,y)) x = D l (t,x) := by
      apply ContinuousLinearMap.ext
      intro d
      let L₀ := fderiv ℝ (fun y => P l (t,y)) x
      have hd : ∑ i : ι, C i d • e i = d := by
        change ∑ i : ι, e.repr d i • e i = d
        exact e.sum_repr d
      change L₀ d = _
      conv_lhs => rw [← hd,map_sum]
      simp only [D,_root_.sum_apply,smulRight_apply]
      exact sum_congr rfl (fun i _ => L₀.map_smul _ _)
    exact he ▸ hs.hasFDerivAt
  let D' (l : List X) (z : (ℝ × X)) := (fst ℝ ℝ X).smulRight (Q l z)+
      (D l z).comp (snd ℝ ℝ X)
  have hDer (l : List X) (z : (ℝ × X)) (hz : z ∈ S) : HasFDerivWithinAt (P l) (D' l z) S z :=
    hasFDerivWithinAt_of_particlePartials hz.1 (hPJ l) (hQ l).continuousOn (hDx l z.1 z.2)
  have hSlice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ℝ × X → V}
      (hW : DifferentiableOn ℝ W S) {t : ℝ} (ht : t ∈ I) (x : X) :
      fderiv ℝ (fun y => W (t,y)) x =
        (fderivWithin ℝ W S (t,x)).comp (inr ℝ ℝ X) := by
    have hd := (hW (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
    exact (hd.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
      (Filter.Eventually.of_forall fun y => ⟨ht,mem_univ y⟩)).fderiv
  have hJets {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ℝ × X → V}
      (hW : ContDiffOn ℝ ∞ W S) (l : List X) {t : ℝ} (ht : t ∈ I) :
      (fun x => orderedDerivativeWithin S (l.map (fun d => ((0:ℝ),d))) W (t,x)) =
        fun x => pathLabelJet l W (t,x) := by
    induction l with
    | nil => rfl
    | cons d l ih =>
        funext x
        let w := orderedDerivativeWithin S (l.map (fun d => ((0:ℝ),d))) W
        have hd := (orderedDerivativeWithin_contDiffOn hSlab hW
          (l.map (fun d => ((0:ℝ),d)))).differentiableOn (by simp)
        change fderivWithin ℝ w S (t,x) (0,d) = fderiv ℝ (fun y => pathLabelJet l W (t,y)) x d
        change (fun x => w (t,x)) = _ at ih
        rw [← ih,hSlice hd ht x]
        rfl
  have hCoeff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ℝ × X → V}
      (hW : ContDiffOn ℝ ∞ W S) (l : List X) : ContDiffOn ℝ ∞ (pathLabelJet l W) S := by
    refine (orderedDerivativeWithin_contDiffOn hSlab hW (l.map (fun d => ((0:ℝ),d)))).congr ?_
    rintro ⟨t,x⟩ hz
    exact (congrFun (hJets hW l hz.1) x).symm
  have hRead (l : List X) : EqOn (Q l) (fun z =>
      ((derivativePartitions l).map fun p => pathLabelJet p.1 L z (P p.2 z)).sum+
        pathLabelJet l G z) S := by
    rintro ⟨t,x⟩ hz
    have hL₀ : ContDiff ℝ ∞ (fun a => L (t,a)) := contDiffOn_univ.mp
      (hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun a _ => ⟨hz.1,mem_univ a⟩))
    have hG₀ : ContDiff ℝ ∞ (fun a => G (t,a)) := contDiffOn_univ.mp
      (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun a _ => ⟨hz.1,mem_univ a⟩))
    change orderedDerivative l (fun a => L (t,a) (u (t,a))+G (t,a)) x = _
    rw [orderedDerivative_add isOpen_univ l (hL₀.clm_apply (hUs t)).contDiffOn hG₀.contDiffOn
      (mem_univ x)]
    exact congrArg (fun e => e+pathLabelJet l G (t,x))
      (orderedDerivative_clm_apply isOpen_univ l hL₀.contDiffOn (hUs t).contDiffOn (mem_univ x))
  have hInd (n : ℕ) : ∀ l, ContDiffOn ℝ n (P l) S := by
    induction n with
    | zero => exact fun l => contDiffOn_zero.mpr (hP l).continuousOn
    | succ n ih =>
      intro l
      have hLim : (n : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
      have hSum (W : List (List X × List X)) : ContDiffOn ℝ n
          (fun z => (W.map fun p => pathLabelJet p.1 L z (P p.2 z)).sum) S := by
        induction W with
        | nil => exact contDiffOn_const
        | cons p W ihW =>
          exact (((hCoeff hL p.1).of_le hLim).clm_apply (ih p.2)).add ihW
      have hQn : ContDiffOn ℝ n (Q l) S :=
        ((hSum (derivativePartitions l)).add ((hCoeff hG l).of_le hLim)).congr (hRead l)
      have hDn : ContDiffOn ℝ n (D l) S := by
        unfold D
        exact ContDiffOn.sum fun i _ =>
          ((smulRightL ℝ X E (C i)).contDiff.comp_contDiffOn (ih (e i::l)))
      have hDn' : ContDiffOn ℝ n (D' l) S :=
        ((smulRightL ℝ (ℝ × X) E (fst ℝ ℝ X)).contDiff.comp_contDiffOn hQn).add
          (hDn.clm_comp contDiffOn_const)
      rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hSlab]
      refine ⟨?_,D' l,hDn',hDer l⟩
      intro he
      exact ((show ((n : ℕ∞ω) ≠ ω) from WithTop.coe_ne_top) he).elim
  exact fun l => contDiffOn_infty.mpr (fun n => hInd n l)

end

end ChaplyginBlowup
