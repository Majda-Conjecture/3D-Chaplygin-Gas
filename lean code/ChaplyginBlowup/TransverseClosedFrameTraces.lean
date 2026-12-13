import ChaplyginBlowup.ClosedSlabTraceCurrying
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.RayFromParticleFlow

/-! Read the transported frame and its derivative from the actual
closed particle flow. The phase covector and frame use the same
inverse spatial differential, including at the two end faces. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 6500000 in
theorem exists_transverseClosedFrameTraces_of_actualFlow
    {T : ℝ} (hT : 0 < T) {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (R : E →L[ℝ] Space) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hR : range R = {a : Space | ⟪m₀,a⟫ = 0}) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let F := velocityJacobian X
    let M := velocityJacobian v ∘ flowLift X
    let E₀ (z : SpaceTime) := (F z).comp R
    let E₁ (z : SpaceTime) := (M z).comp (E₀ z)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ v S →
    ∃ (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (V : Space → Trace T (Space →L[ℝ] Space)),
      ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q₁ ∧ ContDiff ℝ ∞ V ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (Q z.2) z.1) S ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (Q₁ z.2) z.1) S ∧
      ∀ x (t : I),
        Q x t = E₀ (t,x) ∧ Q₁ x t = E₁ (t,x) ∧ V x t = M (t,x) ∧
        Q₁ x t = (V x t).comp (Q x t) ∧
        HasDerivWithinAt (traceExtension hT.le (Q x)) (Q₁ x t) I (t:ℝ) ∧
        transportedPhaseCovector X m₀ (t,x) ≠ 0 ∧
        range (Q x t) = {a : Space | ⟪transportedPhaseCovector X m₀ (t,x),a⟫ = 0} := by
  intro I S F M E₀ E₁ hX hv
  have hF : ContDiffOn ℝ ∞ F S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hX 0).1
  have hLift : ContDiffOn ℝ ∞ (flowLift X) S := contDiff_fst.contDiffOn.prodMk hX
  have hM : ContDiffOn ℝ ∞ M S :=
    (profile_timeJet_spatialSliceDerivative hT isOpen_univ hv 0).1.comp hLift
      (fun _ hz => ⟨hz.1,mem_univ _⟩)
  let L := (compL ℝ E Space Space).flip R
  have hE₀ : ContDiffOn ℝ ∞ E₀ S := L.contDiff.comp_contDiffOn hF
  have hE₁ : ContDiffOn ℝ ∞ E₁ S := hM.clm_comp hE₀
  obtain ⟨Q,hQ,hQval⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ E₀ hE₀
  obtain ⟨Q₁,hQ₁,hQ₁val⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ E₁ hE₁
  obtain ⟨V,hV,hVval⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ M hM
  have hQj : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (Q z.2) z.1) S :=
    hE₀.congr (fun z hz => by
      simpa only [traceExtension,projIcc_of_mem hT.le hz.1] using hQval z.2 (mem_univ _) ⟨z.1,hz.1⟩)
  have hQ₁j : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (Q₁ z.2) z.1) S :=
    hE₁.congr (fun z hz => by
      simpa only [traceExtension,projIcc_of_mem hT.le hz.1] using hQ₁val z.2 (mem_univ _) ⟨z.1,hz.1⟩)
  refine ⟨Q,Q₁,V,contDiffOn_univ.mp hQ,contDiffOn_univ.mp hQ₁,contDiffOn_univ.mp hV,hQj,hQ₁j,?_⟩
  intro x t
  have hq := hQval x (mem_univ x) t
  have hq₁ := hQ₁val x (mem_univ x) t
  have hVt := hVval x (mem_univ x) t
  have hFrame : Q₁ x t = (V x t).comp (Q x t) := by rw [hq,hq₁,hVt]
  have hRate : HasDerivWithinAt (traceExtension hT.le (Q x)) (Q₁ x t) I (t:ℝ) := by
    rw [hq₁]
    have h := L.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (hFlow.jacobian_rate t x)
    have he : L (velocityJacobian v (flowLift X (t,x))*velocityJacobian X (t,x)) = E₁ (t,x) := rfl
    rw [he] at h
    exact h.congr_of_mem (fun u hu => by
      rw [traceExtension,projIcc_of_mem hT.le hu]
      change Q x ⟨u,hu⟩ = E₀ (u,x)
      exact hQval x (mem_univ x) ⟨u,hu⟩) t.property
  have hUnit := hFlow.jacobian_isUnit t x
  let m := transportedPhaseCovector X m₀ (t,x)
  have hPair (u : Space) : ⟪m,F (t,x) u⟫ = ⟪m₀,u⟫ := transportedPhaseCovector_pairing hUnit m₀ u
  have hm : m ≠ 0 := by
    intro hz
    have h := hPair m₀
    rw [hz,inner_zero_left,real_inner_self_eq_norm_sq] at h
    exact hm₀ (norm_eq_zero.mp ((sq_eq_zero_iff).mp h.symm))
  refine ⟨hq,hq₁,hVt,hFrame,hRate,hm,?_⟩
  rw [hq]
  ext a
  constructor
  · rintro ⟨y,rfl⟩
    change ⟪m,F (t,x) (R y)⟫ = 0
    rw [hPair]
    have hmem : R y ∈ range R := ⟨y,rfl⟩
    rw [hR] at hmem
    exact hmem
  · intro ha
    let a₀ := Ring.inverse (F (t,x)) a
    have ha₀ : F (t,x) a₀ = a := by
      have h := Ring.mul_inverse_cancel _ hUnit
      exact congrArg (fun C : Space →L[ℝ] Space => C a) h
    have hn : a₀ ∈ range R := by
      rw [hR]
      change ⟪m₀,a₀⟫ = 0
      rw [← hPair a₀,ha₀]
      exact ha
    obtain ⟨y,hy⟩ := hn
    exact ⟨y,by change F (t,x) (R y) = a; rw [hy,ha₀]⟩

end ChaplyginBlowup.Ray
