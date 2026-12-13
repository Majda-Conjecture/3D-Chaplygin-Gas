import ChaplyginBlowup.Ray
import ChaplyginBlowup.OpenAIGeometry.SmoothTimePaths
import Mathlib.Topology.ContinuousMap.Units

/-! The manuscript amplitude operator is smooth in the label as a map
into the continuous time-path space. Inversion uses the nonzero normal
at each time on the compact interval. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev EulerContinuousTimeIntegral EulerContinuousPathCalculus

private def pathBilinear {K E F G : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) :
    C(K,E) →L[ℝ] C(K,F) →L[ℝ] C(K,G) :=
  coefficientMap.comp (B.compLeftContinuous ℝ K)

private theorem pathBilinear_apply {K E F G : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    (u : C(K,E)) (w : C(K,F)) (t : K) : pathBilinear B u w t = B (u t) (w t) := rfl

private theorem contDiff_pathBilinear {K E F G X : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : E →L[ℝ] F →L[ℝ] G) {u : X → C(K,E)} {w : X → C(K,F)}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun a => pathBilinear B (u a) (w a)) :=
  (ContDiff.comp (g := pathBilinear (K := K) B) (f := u)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := C(K,E))
      (F := C(K,F) →L[ℝ] C(K,G)) (pathBilinear B)) hu).clm_apply hw

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9500000 in
theorem exists_amplitudeCoefficient_paths {T : ℝ}
    {M : Space → Trace T (Space →L[ℝ] Space)} {m : Space → Trace T Space}
    (hM : ContDiff ℝ ∞ M) (hm : ContDiff ℝ ∞ m)
    (hn : ∀ a t, m a t ≠ 0) :
    ∃ B : Space → Trace T (Space →L[ℝ] Space), ContDiff ℝ ∞ B ∧
      ∀ a t u, B a t u = amplitudeRhs (M a t) (m a t) u := by
  let I := Icc (0:ℝ) T
  let S := Space →L[ℝ] Space
  let L : Trace T Space →L[ℝ] Trace T Space →L[ℝ] Trace T ℝ :=
    pathBilinear (K := I) (innerSL ℝ (E := Space))
  let q (a : Space) : Trace T ℝ := L (m a) (m a)
  have hq : ContDiff ℝ ∞ q :=
    contDiff_pathBilinear (K := I) (innerSL ℝ (E := Space)) hm hm
  have hqEq (a : Space) (t : I) : q a t = ‖m a t‖^2 := by
    dsimp only [q,L]
    rw [pathBilinear_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  have hUnit (a : Space) : IsUnit (q a) := by
    refine (ContinuousMap.isUnit_iff_forall_isUnit (q a)).mpr ?_
    intro t
    rw [hqEq a t]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn a t)))
  let qInv (a : Space) := Ring.inverse (q a)
  have hInv : ContDiff ℝ ∞ qInv := contDiff_iff_contDiffAt.mpr fun a => by
    obtain ⟨u,hu⟩ := hUnit a
    have hAt : ContDiffAt ℝ ∞ (Ring.inverse : Trace T ℝ → Trace T ℝ) (q a) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hAt.comp a hq.contDiffAt
  have hInvEq (a : Space) (t : I) : qInv a t = (‖m a t‖^2)⁻¹ := by
    have h := congrArg (fun c : Trace T ℝ => c t) (Ring.mul_inverse_cancel (q a) (hUnit a))
    change q a t*qInv a t = 1 at h
    rw [hqEq a t] at h
    exact eq_inv_of_mul_eq_one_right h
  let L₁ : Trace T Space →L[ℝ] Trace T (ℝ →L[ℝ] Space) :=
    (toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).toContinuousLinearMap.compLeftContinuous ℝ I
  let L₂ : Trace T Space →L[ℝ] Trace T (Space →L[ℝ] ℝ) :=
    (innerSL ℝ (E := Space)).compLeftContinuous ℝ I
  let U := L₁ ∘ m
  let V := L₂ ∘ m
  let D (a : Space) := pathBilinear (compL ℝ Space Space ℝ) (V a) (M a)
  let C (a : Space) := pathBilinear (compL ℝ Space ℝ Space) (U a) (D a)
  let B (a : Space) := -M a+pathBilinear (lsmul (E := S) ℝ ℝ) ((2:ℝ) • qInv a) (C a)
  have hU : ContDiff ℝ ∞ U :=
    ContDiff.comp (g := L₁) (f := m)
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Trace T Space)
        (F := Trace T (ℝ →L[ℝ] Space)) L₁) hm
  have hV : ContDiff ℝ ∞ V :=
    ContDiff.comp (g := L₂) (f := m)
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Trace T Space)
        (F := Trace T (Space →L[ℝ] ℝ)) L₂) hm
  have hD : ContDiff ℝ ∞ D := contDiff_pathBilinear (compL ℝ Space Space ℝ) hV hM
  have hC : ContDiff ℝ ∞ C := contDiff_pathBilinear (compL ℝ Space ℝ Space) hU hD
  have h₂ : ContDiff ℝ ∞ (fun a => (2:ℝ) • qInv a) := hInv.const_smul _
  refine ⟨B,hM.neg.add (contDiff_pathBilinear (lsmul (E := S) ℝ ℝ) h₂ hC),?_⟩
  intro a t u
  have hUr : U a t = toSpanSingleton ℝ (m a t) := rfl
  have hVr : V a t = innerSL ℝ (m a t) := rfl
  have hDt : D a t = (V a t).comp (M a t) :=
    pathBilinear_apply (K := I) (compL ℝ Space Space ℝ) (V a) (M a) t
  have hCt : C a t = (U a t).comp (D a t) :=
    pathBilinear_apply (K := I) (compL ℝ Space ℝ Space) (U a) (D a) t
  have hBt : B a t = -(M a t)+((2:ℝ)*qInv a t) • (C a t) := by
    change -(M a t)+pathBilinear (lsmul (E := S) ℝ ℝ) ((2:ℝ) • qInv a) (C a) t = _
    rw [pathBilinear_apply (K := I) (lsmul (E := S) ℝ ℝ) ((2:ℝ) • qInv a) (C a) t]
    rfl
  rw [hBt,hCt,hDt,hUr,hVr,hInvEq a t]
  simp only [add_apply,neg_apply,smul_apply,comp_apply,toSpanSingleton_apply,
    innerSL_apply_apply,smul_smul,amplitudeRhs]
  apply congrArg (fun y : ℝ => -(M a t u)+y • m a t)
  ring

end ChaplyginBlowup.Ray
