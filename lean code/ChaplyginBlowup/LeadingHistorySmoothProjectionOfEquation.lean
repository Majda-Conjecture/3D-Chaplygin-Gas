import ChaplyginBlowup.TransverseHistorySmoothProjection

/-! Smooth label dependence of the original history with a fixed nonzero
terminal coordinate. The affine lift is subtracted in the same time
Hilbert space before compressing the variational equation. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 15600000 in
theorem leadingHistory_smoothProjection_of_equation
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {O : Set D} (hO : IsOpen O)
    (G J : D → TimeL2 T E →L[ℝ] TimeL2 T E)
    (hG : ContDiffOn ℝ ∞ G O) (hJ : ContDiffOn ℝ ∞ J O) (ξT : E)
    (w : D → TimeL2 T E)
    (hCo : ∀ x ∈ O, ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le (G x) (J x) u,u⟫)
    (hHistory : ∀ x ∈ O, totalTimeIntegral hT.le (w x) = ξT ∧
      ∃ c : E, transverseHistoryOperator hT.le (G x) (J x) (w x) = timeConstant T c) :
    let A (x : D) := transverseHistoryOperator hT.le (G x) (J x)
    let tot := totalTimeIntegral (E := E) hT.le
    let P₀ := timeMeanZeroProjection (E := E) hT.le
    ContDiffOn ℝ ∞ w O ∧
      ∀ x ∈ O, ∀ v : D,
        tot (fderiv ℝ w x v) = 0 ∧
        P₀ (A x (fderiv ℝ w x v)+((fderiv ℝ A x) v) (w x)) = 0 ∧
        κ*‖fderiv ℝ w x v‖ ≤ ‖P₀ (((fderiv ℝ A x) v) (w x))‖ := by
  intro A tot P₀
  let I := timeBackwardIntegral (E := E) hT.le
  let H := TimeL2 T E
  let V := tot.ker
  let lift : H := timeConstant T (T⁻¹ • ξT)
  let g (x : D) := -(A x lift)
  let op : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) := (compL ℝ H H H) I
  have hA : ContDiffOn ℝ ∞ A O := by
    change ContDiffOn ℝ ∞ (G - ((fun R : H →L[ℝ] H => op R) ∘ J)) O
    have hOp := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := H →L[ℝ] H) (F := H →L[ℝ] H) op
    exact hG.sub (hOp.comp_contDiffOn hJ)
  have hg : ContDiffOn ℝ ∞ g O := (hA.clm_apply contDiffOn_const).neg
  have hCV (x : D) (hx : x ∈ O) (u : H) (hu : u ∈ V) : κ*‖u‖^2 ≤ ⟪A x u,u⟫ :=
    hCo x hx u (LinearMap.mem_ker.mp hu)
  let w₀ (x : D) := w x-lift
  have hLift : tot lift = ξT := by
    rw [totalTimeIntegral_timeConstant,smul_smul,mul_inv_cancel₀ hT.ne',one_smul]
  have hPV : P₀ = V.starProjection := timeMeanZeroProjection_eq_starProjection hT
  have hTot (x : D) (hx : x ∈ O) : tot (w x) = ξT := (hHistory x hx).1
  have hP (x : D) (hx : x ∈ O) : P₀ (A x (w x)) = 0 := by
    obtain ⟨c,hc⟩ := (hHistory x hx).2
    change A x (w x) = timeConstant T c at hc
    rw [hc]
    change timeConstant T c-timeConstant T (T⁻¹ • tot (timeConstant T c)) = 0
    rw [totalTimeIntegral_timeConstant,smul_smul,inv_mul_cancel₀ hT.ne',one_smul,sub_self]
  have hEq (x : D) (hx : x ∈ O) : w₀ x ∈ V ∧
      V.starProjection (A x (w₀ x)) = V.starProjection (g x) := by
    constructor
    · apply LinearMap.mem_ker.mpr
      change tot (w x-lift) = 0
      rw [map_sub,hTot x hx,hLift,sub_self]
    · change V.starProjection (A x (w x-lift)) = V.starProjection (-(A x lift))
      rw [← hPV,map_sub,map_sub,map_neg,hP x hx,zero_sub]
  have hw₀ : ContDiffOn ℝ ∞ w₀ O := fixedProjection_contDiffOn_of_equation V hκ A g w₀ hA hg hCV hEq
  have hw : ContDiffOn ℝ ∞ w O := by
    have he : (fun x => w₀ x+lift) = w := funext fun x => sub_add_cancel (w x) lift
    rw [← he]
    exact hw₀.add contDiffOn_const
  refine ⟨hw,?_⟩
  intro x hx v
  have hNear : O ∈ 𝓝 x := hO.mem_nhds hx
  have hwd : HasFDerivAt w (fderiv ℝ w x) x :=
    ((hw.differentiableOn (by simp) x hx).differentiableAt hNear).hasFDerivAt
  have hAd : HasFDerivAt A (fderiv ℝ A x) x :=
    ((hA.differentiableOn (by simp) x hx).differentiableAt hNear).hasFDerivAt
  have hEventually : ∀ᶠ y in 𝓝 x, y ∈ O := hNear
  have hTotEq : (fun _ : D => ξT) =ᶠ[𝓝 x] (fun y => tot (w y)) :=
    hEventually.mono fun y hy => (hTot y hy).symm
  have hTdiff := (tot.hasFDerivAt.comp x hwd).congr_of_eventuallyEq
    hTotEq
  have hTotD : tot (fderiv ℝ w x v) = 0 := by
    have h := congrArg (fun L : D →L[ℝ] E => L v) hTdiff.fderiv
    simpa only [fderiv_const_apply,zero_apply,comp_apply] using h.symm
  have hProjEq : (fun _ : D => (0 : H)) =ᶠ[𝓝 x] (fun y => P₀ (A y (w y))) :=
    hEventually.mono fun y hy => (hP y hy).symm
  have hPdiff := (P₀.hasFDerivAt.comp x (hAd.clm_apply hwd)).congr_of_eventuallyEq hProjEq
  have hProjD : P₀ (A x (fderiv ℝ w x v)+((fderiv ℝ A x) v) (w x)) = 0 := by
    have h := congrArg (fun L : D →L[ℝ] H => L v) hPdiff.fderiv
    simpa only [fderiv_const_apply,zero_apply,comp_apply,add_apply,flip_apply] using h.symm
  refine ⟨hTotD,hProjD,?_⟩
  have hP' := hProjD
  rw [hPV,map_add,add_eq_zero_iff_eq_neg] at hP'
  have hp : V.starProjection (A x (fderiv ℝ w x v)) =
      V.starProjection (-(((fderiv ℝ A x) v) (w x))) := hP'.trans (map_neg _ _).symm
  have bound := fixedProjection_solution_bound V (A x) (hCV x hx) (LinearMap.mem_ker.mpr hTotD) hp
  rw [map_neg,norm_neg,← hPV] at bound
  exact bound

end ChaplyginBlowup.Ray
