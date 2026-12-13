import ChaplyginBlowup.OpenAIGeometry.SmoothTimePaths
import ChaplyginBlowup.PhysicalParticleFlow
import Mathlib.Analysis.Normed.Operator.Banach

/-! Smooth dependence on the initial label for the actual flow.
Use the continuous path norm and invert the derivative of the integral
equation by the affine variational ODE on the same time interval. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff NNReal BoundedContinuousFunction

namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 12000000 in
theorem exists_pathVolterraEquiv {T : ℝ} (hT : 0 ≤ T)
    (B : Trace T (E →L[ℝ] E)) :
    ∃ L : Trace T E ≃L[ℝ] Trace T E,
      (L : Trace T E →L[ℝ] Trace T E) =
        ContinuousLinearMap.id ℝ (Trace T E)-(integral T hT).comp (multiplier B) := by
  let I := integral (E := E) T hT
  let M := multiplier B
  let D := ContinuousLinearMap.id ℝ (Trace T E)-I.comp M
  have hSurj : Function.Surjective D := by
    intro g
    let b := traceExtension hT B
    let a := traceExtension hT g
    have hB : Continuous b := B.continuous.comp continuous_projIcc
    have ha : Continuous a := g.continuous.comp continuous_projIcc
    have hField : Continuous (fun z : ℝ × E => b z.1 (z.2+a z.1)) :=
      (hB.comp continuous_fst).clm_apply (continuous_snd.add (ha.comp continuous_fst))
    have hLip (t : ℝ) : LipschitzWith ‖B‖₊ (fun y => b t (y+a t)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [dist_eq_norm,← map_sub,add_sub_add_right_eq_sub]
      exact (b t).le_of_opNorm_le (B.norm_coe_le_norm _) _
    obtain ⟨w,h₀,hw⟩ := EulerPacketExistence.exists_global_solution
      (f := fun t y => b t (y+a t)) hField hLip (0 : E)
    have hWc : Continuous w := (show Differentiable ℝ w from fun t => (hw t).differentiableAt).continuous
    let W : Trace T E := ⟨fun s => w s,hWc.comp continuous_subtype_val⟩
    let U := W+g
    have hU (t : Icc (0:ℝ) T) : HasDerivWithinAt w (M U t) (Icc 0 T) t := by
      have ht : projIcc 0 T hT (t:ℝ) = t := projIcc_of_mem hT t.property
      have h := (hw t).hasDerivWithinAt (s := Icc 0 T)
      simpa only [b,a,traceExtension,ht,W,U,M,multiplier_apply,
        ContinuousMap.add_apply,ContinuousMap.coe_mk] using h
    have hW : W = I (M U) := by
      ext t
      change w (t:ℝ) = integral T hT (M U) t
      have h := eq_initial_add_integral T hT (M U) w hU t
      simpa only [h₀,zero_add] using h
    refine ⟨U,?_⟩
    change W+g-I (M U) = g
    rw [← hW]
    abel
  have hInj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro u hu
    change u-I (M u) = 0 at hu
    have hEq : u = I (M u) := sub_eq_zero.mp hu
    let a := realIntegral T hT (M u)
    have hD (s : ℝ) : HasDerivAt a (traceExtension hT (M u) s) s :=
      realIntegral_hasDerivAt T hT (M u) s
    have ha : Continuous a := (show Differentiable ℝ a from fun s => (hD s).differentiableAt).continuous
    have hOn (s : ℝ) (hs : s ∈ Icc 0 T) : a s = u ⟨s,hs⟩ :=
      congrArg (fun f : Trace T E => f ⟨s,hs⟩) hEq.symm
    have hBound (s : ℝ) (hs : s ∈ Ico 0 T) :
        ‖traceExtension hT (M u) s‖ ≤ ‖B‖₊*‖a s‖+0 := by
      change ‖multiplier B u (projIcc 0 T hT s)‖ ≤ _
      rw [projIcc_of_mem hT (Ico_subset_Icc_self hs),multiplier_apply,hOn s (Ico_subset_Icc_self hs),add_zero]
      exact (B ⟨s,Ico_subset_Icc_self hs⟩).le_of_opNorm_le (B.norm_coe_le_norm _) _
    have hZero : ‖a 0‖ ≤ 0 := by
      dsimp only [a,realIntegral]
      rw [intervalIntegral.integral_same,norm_zero]
    ext t
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (K := ‖B‖₊) (ε := 0)
      ha.continuousOn (fun s _ => (hD s).hasDerivWithinAt) hZero hBound t t.property
    rw [gronwallBound_ε0,zero_mul,hOn t t.property] at h
    exact norm_le_zero_iff.mp h
  let L := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  exact ⟨L,ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

set_option maxHeartbeats 13000000 in
theorem exists_smooth_particleFlowPaths {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) E E) :
    let v (t : ℝ) (x : E) := A.field (projIcc 0 T hT t) x
    ∃ (X : ℝ → ℝ → E → E) (P : E → Trace T E),
      (∀ s x, X s s x = x) ∧
      (∀ t s x, HasDerivAt (fun r => X r s x) (v t (X t s x)) t) ∧
      (∀ t r s x, X t r (X r s x) = X t s x) ∧
      Continuous (fun z : ℝ × ℝ × E => X z.1 z.2.1 z.2.2) ∧
      ((∀ t, Function.Odd (A.field t)) → ∀ t s x, X t s (-x) = -X t s x) ∧
      ContDiff ℝ ∞ P ∧ (∀ x (t : Icc (0:ℝ) T), P x t = X t 0 x) ∧
      ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
        integral T hT (A.superposition (P x)) := by
  intro v
  have hv : Continuous (Function.uncurry v) := by
    change Continuous (fun z : ℝ × E => A.field (projIcc 0 T hT z.1) z.2)
    fun_prop
  let K := ‖A.derivative.field‖₊
  have hK (t : ℝ) : LipschitzWith K (v t) := by
    let s := projIcc 0 T hT t
    apply lipschitzWith_of_nnnorm_fderiv_le ((A.smooth s).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (A.field s : E → E) x‖ ≤ ‖A.derivative.field‖
    rw [← A.derivativeField_eq]
    exact ((A.derivative.field s).norm_coe_le_norm x).trans
      (A.derivative.field.norm_coe_le_norm s)
  obtain ⟨X,hInit,hX,hComp,hLip,hOdd⟩ := exists_particleFlow hv hK
  have hB (t : ℝ) (x : E) : ‖v t x‖ ≤ ‖A.field‖ :=
    ((A.field (projIcc 0 T hT t)).norm_coe_le_norm x).trans (A.field.norm_coe_le_norm _)
  have hC := continuous_particleFlow_of_bounded_speed hB X hInit hX hComp hLip
  let hMap : C(E × Icc (0:ℝ) T,E) :=
    ⟨fun z => X z.2 0 z.1,hC.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst))⟩
  let P := hMap.curry
  let I := integral (E := E) T hT
  let G (u : Trace T E) := u-I (A.superposition u)
  let H : E →L[ℝ] Trace T E := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)
  have hG : ContDiff ℝ ∞ G := contDiff_id.sub (I.contDiff.comp A.superposition_contDiff)
  have hEq (x : E) : G (P x) = H x := by
    have hDer (t : Icc (0:ℝ) T) :
        HasDerivWithinAt (fun s => X s 0 x) (A.superposition (P x) t) (Icc 0 T) t := by
      have h := (hX t 0 x).hasDerivWithinAt (s := Icc 0 T)
      simpa only [v,projIcc_of_mem hT t.property,SmoothTimeField.superposition_apply,P,hMap,
        ContinuousMap.curry_apply,ContinuousMap.coe_mk] using h
    have hP : P x = H x+I (A.superposition (P x)) := by
      ext t
      exact (eq_initial_add_integral T hT (A.superposition (P x)) (fun s => X s 0 x) hDer t).trans
        (by rw [hInit 0 x]; rfl)
    exact sub_eq_iff_eq_add.mpr hP
  refine ⟨X,P,hInit,hX,hComp,hC,fun h => hOdd (fun t x => h (projIcc 0 T hT t) x),?_,fun _ _ => rfl,
    fun x => sub_eq_iff_eq_add.mp (hEq x)⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨L,hL⟩ := exists_pathVolterraEquiv hT (A.derivative.superposition (P x))
  apply EulerSmoothImplicitLift.contDiffAt_of_identity P G H x ∞ (by simp)
    P.continuous.continuousAt hG.contDiffAt H.contDiff.contDiffAt L _ hEq
  rw [hL]
  exact (hasFDerivAt_id (P x)).sub (I.hasFDerivAt.comp (P x) (A.superposition_hasFDerivAt (P x)))

end ChaplyginBlowup
