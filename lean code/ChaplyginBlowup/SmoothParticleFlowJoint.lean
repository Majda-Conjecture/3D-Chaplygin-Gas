import ChaplyginBlowup.SmoothParticleFlowJets
import ChaplyginBlowup.JointFromTimeDerivatives
import ChaplyginBlowup.SobolevCompactSliceJets
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! The smooth families of physical spatial jets recover joint
time-space smoothness, including within derivatives at time zero. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
attribute [local instance 1001] NormedAddCommGroup.toSeminormedAddCommGroup PseudoMetricSpace.toUniformSpace UniformSpace.toTopologicalSpace NormedSpace.toModule

namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral Sobolev Acoustic

set_option maxHeartbeats 12500000 in
theorem contDiffOn_timeSpace_of_spatialJet_equations {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} (hT : 0 < T) (X : ℝ → E → V)
    (F : (j : ℕ) → ℝ × E → E [×j]→L[ℝ] V)
    (hX : ∀ t, ContDiff ℝ ∞ (X t)) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set E)
    let J (j : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ j (X z.1) z.2
    (∀ j, ContinuousOn (J j) S) →
    (∀ j, ContinuousOn (F j) S) →
    (∀ j t, t ∈ Icc (0:ℝ) T → ∀ x,
      HasDerivWithinAt (fun r => J j (r,x)) (F j (t,x)) (Icc 0 T) t) →
    (∀ m : ℕ, (∀ j, ContDiffOn ℝ m (J j) S) → ∀ j, ContDiffOn ℝ m (F j) S) →
    ContDiffOn ℝ ∞ (Function.uncurry X) S := by
  intro S J hJ hF hDer hStep
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hSmooth (m : ℕ) : ∀ j, ContDiffOn ℝ m (J j) S := by
    induction m with
    | zero =>
      intro j
      exact contDiffOn_zero.mpr (hJ j)
    | succ m ih =>
      intro j
      let W := E [×j]→L[ℝ] V
      let C : (E [×j+1]→L[ℝ] V) ≃ₗᵢ[ℝ] (E →L[ℝ] W) :=
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) V
      let D (z : ℝ × E) : ℝ × E →L[ℝ] W :=
        (fst ℝ ℝ E).smulRight (F j z)+(C (J (j+1) z)).comp (snd ℝ ℝ E)
      have hD : ContDiffOn ℝ m D S := by
        have hLeft : ContDiffOn ℝ m (fun z : ℝ × E => (fst ℝ ℝ E).smulRight (F j z)) S :=
          contDiffOn_const.smulRight (hStep m ih j)
        have hCurry : ContDiffOn ℝ m (fun z : ℝ × E => C (J (j+1) z)) S := by
          let curryL : (E [×j+1]→L[ℝ] V) →ₗ[ℝ] (E →L[ℝ] W) :=
            { toFun := fun f => C f
              map_add' := by intro f g; ext x v; rfl
              map_smul' := by intro c f; ext x v; rfl }
          have hNorm (f : E [×j+1]→L[ℝ] V) : ‖curryL f‖ ≤ 1 * ‖f‖ := by
            change ‖C f‖ ≤ 1 * ‖f‖
            simpa only [one_mul] using (C.norm_map f).le
          let curryCLM : (E [×j+1]→L[ℝ] V) →L[ℝ] (E →L[ℝ] W) :=
            LinearMap.mkContinuous (f := curryL) 1 hNorm
          change ContDiffOn ℝ m (fun z : ℝ × E => curryCLM (J (j+1) z)) S
          have hCurryCLM : ContDiff ℝ (m : ℕ∞ω)
              (fun f : E [×j+1]→L[ℝ] V => (curryCLM f : E →L[ℝ] W)) :=
            ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×j+1]→L[ℝ] V)
              (F := E →L[ℝ] W) curryCLM
          exact hCurryCLM.comp_contDiffOn (ih (j+1))
        have hRight : ContDiffOn ℝ m
            (fun z : ℝ × E => (C (J (j+1) z)).comp (snd ℝ ℝ E)) S :=
          hCurry.clm_comp contDiffOn_const
        exact hLeft.add hRight
      rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS]
      refine ⟨by simp,D,hD,?_⟩
      rintro ⟨t,x⟩ ht
      have hSpace : HasFDerivAt (fun y : E => J j (t,y)) (C (J (j+1) (t,x))) x := by
        have h := ((hX t).differentiable_iteratedFDeriv (m := j)
          (ENat.natCast_lt_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) j) x).hasFDerivAt
        rw [fderiv_iteratedFDeriv] at h
        exact h
      exact hasFDerivWithinAt_of_time_and_space (convex_Icc 0 T) (hF j) (hDer j) ht.1 hSpace
  let ev : (E [×0]→L[ℝ] V) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ (E [×0]→L[ℝ] V)).flipMultilinear (fun i => i.elim0)
  have hEval : Function.uncurry X = ev ∘ J 0 := by
    funext z
    exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := X z.1) (x := z.2) (fun i => i.elim0)).symm
  rw [hEval]
  exact ev.contDiff.comp_contDiffOn (contDiffOn_infty.mpr (fun m => hSmooth m 0))

set_option maxHeartbeats 15500000 in
theorem smoothParticleFlow_contDiffOn {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT.le (A.superposition (P x))) :
    let v (z : SpaceTime) := A.field (projIcc 0 T hT.le z.1) z.2
    let X (z : SpaceTime) := traceExtension hT.le (P z.2) z.1
    let S := Icc 0 T ×ˢ (univ : Set Space)
    (∀ m, ContDiffOn ℝ ∞
      (fun z : SpaceTime => iteratedFDeriv ℝ m (fun x => v (z.1,x)) z.2) S) →
    ContDiffOn ℝ ∞ X S := by
  intro v X S hv
  let J (m : ℕ) (z : SpaceTime) := iteratedFDeriv ℝ m (fun x => X (z.1,x)) z.2
  let V (m : ℕ) (z : SpaceTime) := iteratedFDeriv ℝ m (fun x => v (z.1,X (z.1,x))) z.2
  let E₀ : (Space [×0]→L[ℝ] Space) →L[ℝ] Space :=
    (ContinuousLinearMap.id ℝ (Space [×0]→L[ℝ] Space)).flipMultilinear (fun i => i.elim0)
  have hJ₀ : X = E₀ ∘ J 0 := by
    funext z
    change X z = iteratedFDeriv ℝ 0 (fun x => X (z.1,x)) z.2 (fun i => i.elim0)
    exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := fun x : Space => X (z.1,x))
      (x := z.2) (fun i => i.elim0)).symm
  have hXt (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => X (t,x)) := by
    let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)
    have hEval : (fun x : Space => X (t,x)) = eval ∘ P := rfl
    rw [hEval]
    exact eval.contDiff.comp hP
  have hJets := particleFlowSpatialJets_hasDerivWithinAt hT.le A hP hEq
  refine contDiffOn_timeSpace_of_spatialJet_equations hT (fun t x => X (t,x)) V hXt
    (fun j => (hJets j).1.continuousOn) (fun j => (hJets j).2.1.continuousOn)
    (fun j => (hJets j).2.2) ?_
  intro m ih j
  have hXₘ : ContDiffOn ℝ m X S := by
    rw [hJ₀]
    exact E₀.contDiff.comp_contDiffOn (ih 0)
  let Y (z : SpaceTime) := (z.1,X z)
  have hY : ContDiffOn ℝ m Y S := contDiffOn_fst.prodMk hXₘ
  have hYs : MapsTo Y S S := fun z hz => ⟨hz.1,mem_univ _⟩
  let L (c : OrderedFinpartition j) := c.compAlongOrderedFinpartitionL ℝ Space Space Space
  let K (c : OrderedFinpartition j) (z : SpaceTime) :=
    iteratedFDeriv ℝ c.length (fun x : Space => v (z.1,x)) (X z)
  let F (c : OrderedFinpartition j) (z : SpaceTime) := L c (K c z) (fun i => J (c.partSize i) z)
  have hTerm (c : OrderedFinpartition j) : ContDiffOn ℝ m (F c) S := by
    let W (z : SpaceTime) := (K c z,fun i => J (c.partSize i) z)
    have hk : ContDiffOn ℝ m (K c) S :=
      ((hv c.length).of_le
        (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) m)).comp hY hYs
    have hW : ContDiffOn ℝ m W S := hk.prodMk (contDiffOn_pi.mpr (fun i => ih (c.partSize i)))
    have hL := (L c).analyticOnNhd_uncurry_of_multilinear (s := univ)
    exact hL.contDiff.comp_contDiffOn hW
  have hSum : ContDiffOn ℝ m (fun z => ∑ c : OrderedFinpartition j, F c z) S :=
    ContDiffOn.sum (fun c _ => hTerm c)
  apply hSum.congr
  intro z _
  let f (x : Space) := X (z.1,x)
  let g (x : Space) := v (z.1,x)
  have hg : ContDiff ℝ ∞ g := A.smooth (projIcc 0 T hT.le z.1)
  have hvj : V j z = iteratedFDeriv ℝ j (g ∘ f) z.2 := rfl
  rw [hvj,iteratedFDeriv_comp hg.contDiffAt (hXt z.1).contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) j)]
  rfl

end ChaplyginBlowup
