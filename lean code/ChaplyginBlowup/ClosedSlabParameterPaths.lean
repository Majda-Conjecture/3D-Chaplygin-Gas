import ChaplyginBlowup.OpenAIGeometry.SmoothTimePaths
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Closed time and smooth Euclidean parameters give a smooth map into
the normed space of continuous time paths. This is used with the joint
particle-label and angular parameters of the transverse profiles. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral EulerContinuousPathCalculus

section

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [ProperSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedSlabParameterPath {T : ℝ} {F : ℝ × X → E}
    (hF : ContinuousOn F (Icc (0:ℝ) T ×ˢ (univ : Set X))) (x : X) : Trace T E :=
  ⟨fun t => F (t,x),hF.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun t => ⟨t.property,mem_univ x⟩)⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
private theorem closedSlabParameterPath_continuous {T : ℝ} {F : ℝ × X → E}
    (hF : ContinuousOn F (Icc (0:ℝ) T ×ˢ (univ : Set X))) :
    Continuous (closedSlabParameterPath hF) := by
  let I := Icc (0:ℝ) T
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr ?_
  intro ε hε
  let S := I ×ˢ Metric.closedBall x 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,hδF⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous (hF.mono (prod_mono Subset.rfl (subset_univ _))))
    (ε/2) (half_pos hε)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,fun y hy => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t => ?_
  change ‖F (t,y)-F (t,x)‖ ≤ ε/2
  have hy' : y ∈ Metric.closedBall x 1 := (lt_min_iff.mp hy).2.le
  have he := hδF ((t:ℝ),y) ⟨t.property,hy'⟩ (t,x)
    ⟨t.property,Metric.mem_closedBall_self zero_le_one⟩
    (by simpa only [dist_prod_same_left] using (lt_min_iff.mp hy).1)
  exact (by rwa [dist_eq_norm] at he : ‖F (t,y)-F (t,x)‖ < ε/2).le

set_option maxHeartbeats 12500000 in
private theorem closedSlabParameterPath_hasFDerivAt {T : ℝ} {F : ℝ × X → E}
    (hF : ContinuousOn F (Icc (0:ℝ) T ×ˢ (univ : Set X)))
    {D : ℝ × X → X →L[ℝ] E}
    (hD : ContinuousOn D (Icc (0:ℝ) T ×ˢ (univ : Set X)))
    (hDiff : ∀ t ∈ Icc 0 T, ∀ y, HasFDerivAt (fun x => F (t,x)) (D (t,y)) y) (x : X) :
    HasFDerivAt (closedSlabParameterPath hF)
      ((multiplier (closedSlabParameterPath hD x)).comp (ContinuousLinearMap.const ℝ (Icc 0 T))) x := by
  let I := Icc (0:ℝ) T
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let S := I ×ˢ Metric.closedBall x 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,hδD⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous (hD.mono (prod_mono Subset.rfl (subset_univ _)))) ε hε
  let r := min (δ/2) 1
  have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr₁ : r ≤ 1 := min_le_right _ _
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hy' := Metric.ball_subset_closedBall hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun t => ?_
  change ‖F (t,y)-F (t,x)-D (t,x) (y-x)‖ ≤ ε*‖y-x‖
  let g (a : X) := F (t,a)-D (t,x) (a-x)
  have hDer (a : X) (ha : a ∈ Metric.closedBall x r) :
      HasFDerivWithinAt g (D (t,a)-D (t,x)) (Metric.closedBall x r) a :=
    ((hDiff t t.property a).sub ((D (t,x)).hasFDerivAt.comp a
      ((hasFDerivAt_id a).sub_const x))).hasFDerivWithinAt
  have hBd (a : X) (ha : a ∈ Metric.closedBall x r) : ‖D (t,a)-D (t,x)‖ ≤ ε := by
    have he := hδD ((t:ℝ),a) ⟨t.property,ha.trans hr₁⟩ (t,x)
      ⟨t.property,Metric.mem_closedBall_self zero_le_one⟩
      (by simpa only [dist_prod_same_left] using (show dist a x ≤ r from ha).trans_lt hrδ)
    exact (by rwa [dist_eq_norm] at he : ‖D (t,a)-D (t,x)‖ < ε).le
  have h := (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hDer hBd
    (Metric.mem_closedBall_self hr.le) hy'
  have he : g y-g x = F (t,y)-F (t,x)-D (t,x) (y-x) := by
    dsimp only [g]
    rw [sub_self,map_zero,sub_zero]
    abel
  rw [← he]
  exact h

set_option maxHeartbeats 18500000 in
set_option synthInstance.maxSize 256 in
theorem closedSlabParameterPath_contDiff {T : ℝ} (hT : 0 < T) {F : ℝ × X → E}
    (hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set X))) :
    ContDiff ℝ ∞ (closedSlabParameterPath hF.continuousOn) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set X)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hAll (n : ℕ) : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (f : ℝ × X → V) (hf : ContDiffOn ℝ ∞ f S),
      ContDiff ℝ n (closedSlabParameterPath hf.continuousOn) := by
    induction n with
    | zero =>
        intro V _ _ f hf
        exact contDiff_zero.mpr (closedSlabParameterPath_continuous hf.continuousOn)
    | succ n ih =>
        intro V _ _ f hf
        let D (z : ℝ × X) := (fderivWithin ℝ f S z).comp (inr ℝ ℝ X)
        have hD : ContDiffOn ℝ ∞ D S :=
          (hf.fderivWithin hS (m := ∞) (by simp)).clm_comp contDiffOn_const
        have hSlice (t : ℝ) (ht : t ∈ I) (x : X) : HasFDerivAt (fun y => f (t,y)) (D (t,x)) x :=
          ((hf.differentiableOn (by simp) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt).comp_hasFDerivAt x
            (hasFDerivAt_prodMk_right t x) (Filter.Eventually.of_forall fun y => ⟨ht,mem_univ y⟩)
        let J : Trace T (X →L[ℝ] V) →L[ℝ] X →L[ℝ] Trace T V :=
          ((compL ℝ X (Trace T X) (Trace T V)).flip (ContinuousLinearMap.const ℝ I)).comp coefficientMap
        have hJ (x : X) : HasFDerivAt (closedSlabParameterPath hf.continuousOn)
            (J (closedSlabParameterPath hD.continuousOn x)) x :=
          closedSlabParameterPath_hasFDerivAt hf.continuousOn hD.continuousOn hSlice x
        have he : fderiv ℝ (closedSlabParameterPath hf.continuousOn) = J ∘
            closedSlabParameterPath hD.continuousOn := funext fun x => (hJ x).fderiv
        rw [Nat.cast_succ,contDiff_succ_iff_fderiv,he]
        have hJc : ContDiff ℝ n (⇑J) :=
          ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n:ℕ∞ω))
            (E := Trace T (X →L[ℝ] V)) (F := X →L[ℝ] Trace T V) J
        exact ⟨fun x => (hJ x).differentiableAt,fun h => (WithTop.coe_ne_top h).elim,
          hJc.comp (ih (X →L[ℝ] V) D hD)⟩
  exact contDiff_infty.mpr fun n => hAll n E F hF

end

end ChaplyginBlowup
