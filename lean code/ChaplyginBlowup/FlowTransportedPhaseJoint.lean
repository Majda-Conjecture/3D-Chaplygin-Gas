import ChaplyginBlowup.FlowTransportedPhase
import ChaplyginBlowup.ParticleForwardJointSmooth
import ChaplyginBlowup.ParticleInverseJointSmooth
import ChaplyginBlowup.RayClosedNormalPaths

/-! The phase, its gradient, and the coefficient path for the
amplitude are read from the same actual forward and inverse flows. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Ray Newtonian

set_option maxHeartbeats 16000000 in
theorem exists_smooth_flowTransportedPhase {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (x₀ : Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let v (z : SpaceTime) := A.field (projIcc 0 T hT.le z.1) z.2
    ContDiffOn ℝ ∞ v S →
    ∃ (X Y : SpaceTime → Space) (φ : SpaceTime → ℝ) (m : SpaceTime → Space)
      (P : Space → Trace T Space)
      (M : Space → Trace T (Space →L[ℝ] Space)) (N : Space → Trace T Space),
      ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
      ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ m S ∧
      ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ P ∧
      (∀ t a, Y (t,X (t,a)) = a ∧ X (t,Y (t,a)) = a) ∧
      (∀ t a, φ (t,X (t,a)) = ⟪m₀,a-x₀⟫_ℝ) ∧
      (∀ a, X (0,a) = a ∧ N a (leftEndpoint hT.le) = m₀) ∧
      (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧
        ‖m₀‖*Real.exp (-‖A.derivative.field‖*z.1) ≤ ‖m z‖ ∧
        fderivWithin ℝ φ S z (1,v z) = 0) ∧
      ∀ a (t : I),
        P a t = X (t,a) ∧ M a t = fderiv ℝ (fun x => v (t,x)) (X (t,a)) ∧
        N a t = m (t,X (t,a)) ∧
        HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) I t ∧
        HasDerivWithinAt (traceExtension hT.le (N a)) (-((M a t).adjoint (N a t))) I t := by
  intro I S v hv
  obtain ⟨C,Φ,F,P,hInit,hODE,hComp,_,hCont,hφ,hΦ,hΦ₀,hPull,hP,hPc,hEq,hInfo⟩ :=
    exists_flowTransportedPhase hT.le A hm₀ x₀
  let X (z : SpaceTime) := C z.1 0 z.2
  let Y (z : SpaceTime) := C 0 z.1 z.2
  let φ (z : SpaceTime) := Φ z.1 z.2
  let m (z : SpaceTime) := gradient (Φ z.1) z.2
  have hTx (t : ℝ) (ht : t ∈ I) (a : Space) :
      HasDerivWithinAt (fun s => C s 0 a) (v (t,C t 0 a)) I t :=
    (hODE t 0 a).hasDerivWithinAt
  have hFx (t : ℝ) (ht : t ∈ I) (a : Space) :
      HasFDerivAt (C t 0) (F t a : Space →L[ℝ] Space) a := ((hInfo t ht).2 a).1
  have hXs : ContDiffOn ℝ ∞ X S := by
    have h := smoothParticleForward_contDiffOn hT A hP hEq hv []
    apply h.congr
    rintro ⟨t,x⟩ ht
    change C t 0 x = P x (projIcc 0 T hT.le t)
    rw [projIcc_of_mem hT.le ht.1]
    exact (hPc x ⟨t,ht.1⟩).symm
  have hYs : ContDiffOn ℝ ∞ Y S :=
    particleInverse_contDiffOn hT C (fun t x => v (t,x)) F hInit hComp hCont hTx hFx hv.continuousOn hXs
  have hφs : ContDiffOn ℝ ∞ φ S := by
    refine ((innerSL ℝ m₀).contDiff.comp_contDiffOn (hYs.sub (contDiffOn_const (c := x₀)))).congr ?_
    intro z _
    exact (hΦ z.1 z.2).trans (innerSL_apply_apply ℝ m₀ _).symm
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hms : ContDiffOn ℝ ∞ m S := by
    let G (i : Fin 3) (z : SpaceTime) := fderivWithin ℝ φ S z (0,axis i)
    have hG (i : Fin 3) : ContDiffOn ℝ ∞ (G i) S := by
      exact (hφs.fderivWithin hS (by simp)).clm_apply contDiffOn_const
    refine (ContDiffOn.sum (fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
      (hG i).smul (contDiffOn_const (c := axis i)))).congr ?_
    rintro ⟨t,x⟩ hz
    change gradient (Φ t) x = ∑ i : Fin 3, G i (t,x) • axis i
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (gradient (Φ t) x)]
    apply sum_congr rfl
    intro i _
    have hD := orderedDerivativeWithin_spaceSlice (uniqueDiffOn_Icc hT) hφs hz.1 [axis i] x
    change G i (t,x) = fderiv ℝ (Φ t) x (axis i) at hD
    rw [← inner_gradient_left,inner_axis] at hD
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      congrArg (fun z : ℝ => z • axis i) hD.symm
  obtain ⟨M,N,hM,hN,hN₀,hMN⟩ := exists_closedParticle_normalPaths hT.le A hP hEq hm₀
  refine ⟨X,Y,φ,m,P,M,N,hXs,hYs,hφs,hms,hM,hN,hP,?_,hPull,?_,?_,?_⟩
  · intro t a
    exact ⟨(hComp 0 t 0 a).trans (hInit 0 a),(hComp t 0 t a).trans (hInit t a)⟩
  · intro a
    exact ⟨hInit 0 a,hN₀ a⟩
  · rintro ⟨t,x⟩ hx
    have hRet : C t 0 (C 0 t x) = x := (hComp t 0 t x).trans (hInit t x)
    have hLower := ((hInfo t hx.1).2 (C 0 t x)).2.2
    rw [hRet] at hLower
    refine ⟨rfl,hLower,?_⟩
    have he : φ = fun z => ⟪m₀,C 0 z.1 z.2-x₀⟫_ℝ := funext fun z => hΦ z.1 z.2
    rw [he]
    exact particlePhase_material_derivative hT C (fun t x => v (t,x)) F hInit hComp
      hCont hv.continuousOn hTx hFx m₀ x₀ hx.1 x
  · intro a t
    obtain ⟨hMt,hNt,hNne,hND⟩ := hMN a t
    have hXrep : (fun x => P x t) = C t 0 := funext fun x => hPc x t
    have hC := hFx t t.property a
    have hL := ((hInfo t t.property).2 a).2.1
    rw [hXrep,hC.fderiv] at hNt
    have hr : Ring.inverse (F t a : Space →L[ℝ] Space) =
        ((F t a).symm : Space →L[ℝ] Space) := Ring.inverse_unit (F t a).toUnit
    rw [hr,← hL] at hNt
    refine ⟨hPc a t,?_,hNt,hTx t t.property a,hND⟩
    change M a t = fderiv ℝ (fun x => A.field (projIcc 0 T hT.le t) x) (C t 0 a)
    rw [projIcc_of_mem hT.le t.property,Subtype.coe_eta,← hPc a t]
    exact hMt

end ChaplyginBlowup.Acoustic
