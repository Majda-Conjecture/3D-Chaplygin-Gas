import ChaplyginBlowup.OuterTimeFaceReflection
import ChaplyginBlowup.OuterClosedJointCoefficientExtension
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The second-order time representative of a physical coefficient uses only
its one-sided data. The spatial regularity of every individual slice and
each available bounded spatial trace pass through the same reflection. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_closedTimeReflection {T : ℝ} (hT : 0 < T) {f : SpaceTime → E}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) : Continuous (closedTimeReflection hT f) := by
  let s := reflectionTime hT
  let a (t : ℝ) : ℝ := projIcc 0 T hT.le (s t)
  have cs : Continuous s := continuous_subtype_val.comp continuous_projIcc
  have ca : Continuous a := continuous_subtype_val.comp (continuous_projIcc.comp cs)
  have sample (τ : ℝ → ℝ) (hτ : Continuous τ) (hm : ∀ t, τ t ∈ Icc 0 T) :
      Continuous (fun z : SpaceTime => f (τ z.1,z.2)) :=
    hf.comp_continuous ((hτ.comp continuous_fst).prodMk continuous_snd) (fun z => ⟨hm z.1,mem_univ _⟩)
  have s₀ := sample _ ca (fun t => (reflection_nodes_mem hT t).1)
  have s₁ := sample _ ((continuous_const.mul ca).sub cs) (fun t => (reflection_nodes_mem hT t).2.1)
  have s₂ := sample _ ((continuous_const.mul ca).sub (continuous_const.mul cs)) (fun t => (reflection_nodes_mem hT t).2.2)
  exact ((s₀.const_smul (3:ℝ)).sub (s₁.const_smul (3:ℝ))).add s₂

theorem closedTimeReflection_spatial_smooth {T : ℝ} (hT : 0 < T) {f : SpaceTime → E}
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun x : Space => f (t,x))) (t : ℝ) :
    ContDiff ℝ ∞ (fun x : Space => closedTimeReflection hT f (t,x)) := by
  obtain ⟨ha,hb,hd⟩ := reflection_nodes_mem hT t
  exact (((hs _ ha).const_smul (3:ℝ)).sub ((hs _ hb).const_smul (3:ℝ))).add (hs _ hd)

/-- On any shifted time path, every available finite spatial word of the
reflected field remains continuous in the uniform spatial norm. -/
theorem closedTimeReflection_spatial_traces {T L : ℝ} (hT : 0 < T) {f : SpaceTime → E}
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun x : Space => f (t,x))) {n : ℕ}
    (words : HasContinuousBoundedSpatialDerivativesTo n (fun (t : Icc (0:ℝ) T) x => f (t,x)))
    (τ : Icc (0:ℝ) L → ℝ) (hτ : Continuous τ) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t x => closedTimeReflection hT f (τ t,x)) := by
  let s (t : Icc (0:ℝ) L) := reflectionTime hT (τ t)
  have cs : Continuous s := continuous_subtype_val.comp (continuous_projIcc.comp hτ)
  let a (t : Icc (0:ℝ) L) := projIcc 0 T hT.le (s t)
  let b (t : Icc (0:ℝ) L) : Icc (0:ℝ) T := ⟨2*(a t:ℝ)-s t,(reflection_nodes_mem hT (τ t)).2.1⟩
  let d (t : Icc (0:ℝ) L) : Icc (0:ℝ) T := ⟨3*(a t:ℝ)-2*s t,(reflection_nodes_mem hT (τ t)).2.2⟩
  have ca : Continuous a := continuous_projIcc.comp cs
  have ca' := continuous_subtype_val.comp ca
  have cb : Continuous b := ((continuous_const.mul ca').sub cs).subtype_mk _
  have cd : Continuous d := ((continuous_const.mul ca').sub (continuous_const.mul cs)).subtype_mk _
  have W (p : Icc (0:ℝ) L → Icc (0:ℝ) T) (hp : Continuous p) :
      HasContinuousBoundedSpatialDerivativesTo n (fun t x => f (p t,x)) := by
    intro l hl
    obtain ⟨G,hG,eq⟩ := words l hl
    exact ⟨G ∘ p,hG.comp hp,fun t x => eq _ x⟩
  let A : E →L[ℝ] E := (3:ℝ) • ContinuousLinearMap.id ℝ E
  have half := ((W a ca).map A (fun t => hs _ (a t).property)).sub
    ((W b cb).map A (fun t => hs _ (b t).property))
    (fun t => A.contDiff.comp (hs _ (a t).property)) (fun t => A.contDiff.comp (hs _ (b t).property))
  exact half.add (W d cd) (fun t => (A.contDiff.comp (hs _ (a t).property)).sub
    (A.contDiff.comp (hs _ (b t).property))) (fun t => hs _ (d t).property)

section Hilbert
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The canonical three-sample representative is C² across both time faces
even for noncompact physical data with only pointwise one-sided jets. -/
theorem contDiffOn_closedTimeReflection {T : ℝ} (hT : 0 < T) {f : SpaceTime → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ 2 (closedTimeReflection hT f) (Ioo (-(T/4)) (T+T/4) ×ˢ univ) := by
  obtain ⟨g,hg,_,same⟩ := exists_joint_contDiffTwo_extension_of_closed_smooth hT hf
  rw [← closedTimeReflection_congr hT same]
  exact contDiffOn_closedTimeReflection_of_extension hT hg

end Hilbert
end ChaplyginBlowup.Acoustic
