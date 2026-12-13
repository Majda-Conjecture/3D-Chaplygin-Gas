import ChaplyginBlowup.ParticleSpatialComposition
import ChaplyginBlowup.ParticleJointDerivative
import ChaplyginBlowup.SmoothParticleFlowPaths
import ChaplyginBlowup.CylindricalJets

/-! Joint smoothness of the actual forward flow on a closed time slab.
Taking a spatial derivative of its path integral commutes with time
integration. The resulting time derivatives are the spatial jets of
the actual velocity composed with this very flow. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

open Acoustic TimeSobolev EulerContinuousTimeIntegral

private theorem jet_eval_path
    {T : ℝ} (hT : 0 ≤ T) {P : Space → Trace T Space} (hP : ContDiff ℝ ∞ P)
    (l : List Space) (z : SpaceTime) :
    slabSpatialJet l (fun y => traceExtension hT (P y.2) y.1) z =
      traceExtension hT (orderedDerivative l P z.2) z.1 := by
  let L : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT z.1)
  change orderedDerivative l (L ∘ P) z.2 = L (orderedDerivative l P z.2)
  exact orderedDerivative_map isOpen_univ l L hP.contDiffOn (mem_univ _)

private theorem continuous_jet_eval_path
    {T : ℝ} (hT : 0 ≤ T) {P : Space → Trace T Space} (hP : ContDiff ℝ ∞ P)
    (l : List Space) :
    Continuous (slabSpatialJet l (fun y => traceExtension hT (P y.2) y.1)) := by
  rw [show slabSpatialJet l (fun y => traceExtension hT (P y.2) y.1) =
    (fun z => traceExtension hT (orderedDerivative l P z.2) z.1) from funext (jet_eval_path hT hP l)]
  have h : Continuous (orderedDerivative l P) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hP.contDiffOn)).continuous
  change Continuous (fun z : SpaceTime => orderedDerivative l P z.2 (projIcc 0 T hT z.1))
  fun_prop

set_option maxHeartbeats 14000000 in
theorem smoothParticleForward_contDiffOn {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT.le (A.superposition (P x))) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let v (z : SpaceTime) := A.field (projIcc 0 T hT.le z.1) z.2
    let X (z : SpaceTime) := traceExtension hT.le (P z.2) z.1
    ContDiffOn ℝ ∞ v S → ∀ l, ContDiffOn ℝ ∞ (slabSpatialJet l X) S := by
  intro S v X hv
  let W (x : Space) := A.superposition (P x)
  let Y (z : SpaceTime) := v (z.1,X z)
  let J (l : List Space) := slabSpatialJet l X
  let D (l : List Space) := slabSpatialJet l Y
  have hW : ContDiff ℝ ∞ W := A.superposition_contDiff.comp hP
  have hWY : Y = fun z => traceExtension hT.le (W z.2) z.1 := rfl
  have hJc (l : List Space) : Continuous (J l) := continuous_jet_eval_path hT.le hP l
  have hDc (l : List Space) : Continuous (D l) := by
    change Continuous (slabSpatialJet l Y)
    rw [hWY]
    exact continuous_jet_eval_path hT.le hW l
  have hTj (l : List Space) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      HasDerivWithinAt (fun s => J l (s,x)) (D l (t,x)) (Icc 0 T) t := by
    let K := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T) (M := Space)
    let L := integral T hT.le (E := Space)
    have hSplit : P = fun y => K (id y)+L (W y) := funext hEq
    have hKI : ContDiffOn ℝ ∞ (K ∘ (id : Space → Space)) (univ : Set Space) :=
      (K.contDiff.comp contDiff_id).contDiffOn
    have hLW : ContDiffOn ℝ ∞ (L ∘ W) (univ : Set Space) := (L.contDiff.comp hW).contDiffOn
    have hSplitJ : orderedDerivative l P x =
        K (orderedDerivative l id x)+L (orderedDerivative l W x) := by
      rw [hSplit]
      exact (orderedDerivative_add isOpen_univ l hKI hLW (mem_univ x)).trans (congrArg₂ (·+·)
        (orderedDerivative_map isOpen_univ l K contDiff_id.contDiffOn (mem_univ x))
        (orderedDerivative_map isOpen_univ l L hW.contDiffOn (mem_univ x)))
    have hRep : (fun s => J l (s,x)) = fun s => traceExtension hT.le (orderedDerivative l P x) s :=
      funext fun s => jet_eval_path hT.le hP l (s,x)
    have hR : D l (t,x) = traceExtension hT.le (orderedDerivative l W x) t := by
      change slabSpatialJet l Y (t,x) = _
      rw [hWY]
      exact jet_eval_path hT.le hW l (t,x)
    rw [hRep,hR,hSplitJ]
    change HasDerivWithinAt (fun s => orderedDerivative l id x+
      traceExtension hT.le (L (orderedDerivative l W x)) s)
      ((orderedDerivative l W x) (projIcc 0 T hT.le t)) (Icc 0 T) t
    rw [projIcc_of_mem hT.le ht]
    exact (integral_hasDerivWithinAt T hT.le (orderedDerivative l W x) ⟨t,ht⟩).const_add _
  have hXs (t : ℝ) (_ : t ∈ Icc 0 T) : ContDiff ℝ ∞ (fun x => X (t,x)) := by
    let E : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)
    change ContDiff ℝ ∞ (E ∘ P)
    exact E.contDiff.comp (f := P) hP
  have hVs (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (fun x => v (t,x)) :=
    contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hV (l : List Space) : ContDiffOn ℝ ∞ (slabSpatialJet l v) S := by
    refine (orderedDerivativeWithin_contDiffOn hS hv (l.map (fun d => ((0:ℝ),d)))).congr ?_
    rintro ⟨t,x⟩ ht
    exact (orderedDerivativeWithin_spaceSlice (uniqueDiffOn_Icc hT) hv ht.1 l x).symm
  let B (l : List Space) (z : SpaceTime) :=
    ∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (J (axis i::l) z)
  have hJx (l : List Space) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      HasFDerivAt (fun y => J l (t,y)) (B l (t,x)) x := by
    have hSmooth : ContDiff ℝ ∞ (fun y => J l (t,y)) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hXs t ht).contDiffOn)
    have he : fderiv ℝ (fun y => J l (t,y)) x = B l (t,x) := by
      apply ContinuousLinearMap.ext
      intro d
      let L := fderiv ℝ (fun y => J l (t,y)) x
      have hd : ∑ i : Fin 3, d i • axis i = d := by
        simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr d
      change L d = _
      change L d = (B l (t,x)) d
      conv_lhs => rw [← hd,map_sum]
      simp only [B,_root_.sum_apply,smulRight_apply]
      exact sum_congr rfl (fun i _ => L.map_smul _ _)
    rw [← he]
    exact (hSmooth.differentiable (by simp) x).hasFDerivAt
  let A₀ (l : List Space) (z : SpaceTime) := (fst ℝ ℝ Space).smulRight (D l z)+
    (B l z).comp (snd ℝ ℝ Space)
  have hD (l : List Space) (z : SpaceTime) (hz : z ∈ S) :
      HasFDerivWithinAt (J l) (A₀ l z) S z :=
    hasFDerivWithinAt_of_particlePartials hz.1 (hTj l) (hDc l).continuousOn (hJx l z.1 hz.1 z.2)
  have hDiff (n : ℕ) : ∀ l, ContDiffOn ℝ n (J l) S := by
    induction n with
    | zero => exact fun l => contDiffOn_zero.mpr (hJc l).continuousOn
    | succ n ih =>
      intro l
      have hD₁ : ContDiffOn ℝ n (D l) S :=
        contDiffOn_slabSpatialJet_particleComp hXs ih l v hVs
          (fun q => (hV q).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))
      have hB : ContDiffOn ℝ n (B l) S := by
        unfold B
        exact ContDiffOn.sum fun i _ =>
          ((smulRightL ℝ Space Space (EuclideanSpace.proj i)).contDiff.comp_contDiffOn (ih (axis i::l)))
      have hh : ContDiffOn ℝ n (A₀ l) S :=
        ((smulRightL ℝ SpaceTime Space (fst ℝ ℝ Space)).contDiff.comp_contDiffOn hD₁).add
          (hB.clm_comp contDiffOn_const)
      rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS]
      refine ⟨?_,A₀ l,hh,hD l⟩
      intro he
      exact ((show ((n : ℕ∞ω) ≠ ω) from WithTop.coe_ne_top) he).elim
  exact fun l => contDiffOn_infty.mpr (fun n => hDiff n l)

end ChaplyginBlowup
