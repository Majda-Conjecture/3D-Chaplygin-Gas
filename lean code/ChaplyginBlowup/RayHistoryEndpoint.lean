import ChaplyginBlowup.BoundedSlabEvolution
import ChaplyginBlowup.RayDisplacementFromAmplitude
import ChaplyginBlowup.RayHistoryBoundaryForm

/-! Construct the moving-plane endpoint map by solving the two actual linear
ray equations in operator space. Coercivity gives its inverse on the plane. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

private def amplitudeOperator (M : Space →L[ℝ] Space) (m : Space) : Space →L[ℝ] Space :=
  -M + (2/‖m‖^2) • (toSpanSingleton ℝ m).comp ((innerSL ℝ m).comp M)

private theorem amplitudeOperator_apply (M : Space →L[ℝ] Space) (m u : Space) :
    amplitudeOperator M m u = amplitudeRhs M m u := by
  simp only [amplitudeOperator,amplitudeRhs,add_apply,neg_apply,smul_apply,comp_apply,
    toSpanSingleton_apply,smul_smul,innerSL_apply_apply]
  rw [div_mul_eq_mul_div]

private theorem amplitudeOperator_continuousOn {T : ℝ}
    {M : ℝ → Space →L[ℝ] Space} {m : ℝ → Space}
    (hM : ContinuousOn M (Icc 0 T)) (hm : ContinuousOn m (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, m t ≠ 0) :
    ContinuousOn (fun t => amplitudeOperator (M t) (m t)) (Icc 0 T) := by
  have hR : ContinuousOn (fun t => 2/‖m t‖^2) (Icc 0 T) :=
    continuousOn_const.div (hm.norm.pow 2) (fun t ht => pow_ne_zero _ (norm_ne_zero_iff.2 (hn t ht)))
  have hSpan : ContinuousOn (fun t => toSpanSingleton ℝ (m t)) (Icc 0 T) :=
    (toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).continuous.comp_continuousOn hm
  have hInner : ContinuousOn (fun t => innerSL ℝ (m t)) (Icc 0 T) :=
    (innerSL ℝ (E := Space)).continuous.comp_continuousOn hm
  exact hM.neg.add (hR.smul (hSpan.clm_comp (hInner.clm_comp hM)))

def transversePlane (m : Space) : Submodule ℝ Space :=
  LinearMap.ker (innerSL ℝ m).toLinearMap

theorem mem_transversePlane (m u : Space) : u ∈ transversePlane m ↔ ⟪m,u⟫ = 0 := Iff.rfl

private theorem transversePlane_finrank (m : Space) (hm : m ≠ 0) :
    Module.finrank ℝ (transversePlane m) = 2 := by
  let L := (innerSL ℝ m).toLinearMap
  have hR : LinearMap.range L = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro s
    refine ⟨(s/‖m‖^2) • m,?_⟩
    change ⟪m,(s/‖m‖^2) • m⟫ = s
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 hm))]
  have h : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) = 3 := by
    simpa only [Space,finrank_euclideanSpace_fin] using L.finrank_range_add_finrank_ker
  have hRank : Module.finrank ℝ (LinearMap.range L) = 1 := by
    rw [hR,finrank_top,Module.finrank_self]
  change Module.finrank ℝ (LinearMap.ker L) = 2
  omega

set_option maxHeartbeats 7100000 in
/-- Prescribe a true terminal displacement in the moving tangent plane by
choosing the initial amplitude. The same linear trajectories satisfy the ray
and displacement equations and start with displacement zero. -/
theorem exists_transverseHistoryEndpoint {T : ℝ} (hT : 0 < T)
    {M H : ℝ → Space →L[ℝ] Space} {m : ℝ → Space}
    (hH : ContinuousOn H (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, HasDerivAt M (-(H t+(M t).comp (M t))) t)
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (-((M t).adjoint (m t))) t)
    (hn : ∀ t ∈ Icc 0 T, m t ≠ 0)
    (hCoercive : ∀ η dη : ℝ → Space, η 0 = 0 →
      (∀ t ∈ Icc 0 T, HasDerivAt η (dη t) t) →
      ContinuousOn dη (Icc 0 T) →
      (1/2:ℝ) * (∫ t in 0..T, ‖dη t‖^2) ≤
        ∫ t in 0..T, ⟪dη t,dη t⟫-⟪H t (η t),η t⟫) :
    ∃ U D : ℝ → Space →L[ℝ] Space,
      U 0 = ContinuousLinearMap.id ℝ Space ∧ D 0 = 0 ∧
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => U s x) (amplitudeRhs (M t) (m t) (U t x)) t) ∧
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => D s x) (M t (D t x)+U t x) t) ∧
      ∃ e : transversePlane (m 0) ≃ₗ[ℝ] transversePlane (m T),
        ∀ x : transversePlane (m 0), (e x : Space) = D T x := by
  let B := compL ℝ Space Space Space
  have hMc : ContinuousOn M (Icc 0 T) := fun t ht => (hM t ht).continuousAt.continuousWithinAt
  have hmc : ContinuousOn m (Icc 0 T) := fun t ht => (hm t ht).continuousAt.continuousWithinAt
  have hA := B.continuous.comp_continuousOn (amplitudeOperator_continuousOn hMc hmc hn)
  obtain ⟨U,hU₀,hU',_⟩ := exists_boundedSlabEvolution hT.le
    (fun t => B (amplitudeOperator (M t) (m t))) (fun _ => 0) hA continuousOn_const (ContinuousLinearMap.id ℝ Space)
  have hUc : ContinuousOn U (Icc 0 T) := fun t ht => (hU' t ht).continuousAt.continuousWithinAt
  obtain ⟨D,hD₀,hD',_⟩ := exists_boundedSlabEvolution hT.le (fun t => B (M t)) U
    (B.continuous.comp_continuousOn hMc) hUc 0
  have hUp (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      HasDerivAt (fun s => U s x) (amplitudeRhs (M t) (m t) (U t x)) t := by
    have h := (ContinuousLinearMap.apply ℝ Space x).hasFDerivAt.comp_hasDerivAt t (hU' t ht)
    simpa only [B,compL_apply,add_zero,ContinuousLinearMap.apply_apply,comp_apply,Function.comp_def,
      amplitudeOperator_apply] using h
  have hDp (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      HasDerivAt (fun s => D s x) (M t (D t x)+U t x) t := by
    have h := (ContinuousLinearMap.apply ℝ Space x).hasFDerivAt.comp_hasDerivAt t (hD' t ht)
    simpa only [B,compL_apply,ContinuousLinearMap.apply_apply,add_apply,comp_apply,Function.comp_def] using h
  have hEnd (x : transversePlane (m 0)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      D t x ∈ transversePlane (m t) := by
    apply (mem_transversePlane _ _).2
    have h₀ : (fun s => D s (x : Space)) 0 = 0 := by simp [hD₀]
    have h₁ : ⟪m 0,U 0 (x : Space)⟫ = 0 := by
      rw [hU₀,ContinuousLinearMap.id_apply]
      exact (mem_transversePlane _ _).1 x.property
    exact displacement_tangent_of_amplitude h₀ h₁ hn hm (fun s hs => hUp s hs x)
      (fun s hs => hDp s hs x) t ht
  have hLast : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have hFirst : 0 ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  let L : transversePlane (m 0) →ₗ[ℝ] transversePlane (m T) :=
    LinearMap.codRestrict _ ((D T).toLinearMap.comp (transversePlane (m 0)).subtype)
      (fun x => hEnd x T hLast)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro x hzero
    have hzT : D T (x : Space) = 0 := congrArg Subtype.val hzero
    let η (t : ℝ) := D t (x : Space)
    let u (t : ℝ) := U t (x : Space)
    let dη (t : ℝ) := M t (η t)+u t
    let a (t : ℝ) := 2*⟪m t,M t (u t)⟫/‖m t‖^2
    let ddη (t : ℝ) := -(H t (η t))+a t • m t
    have hη₀ : η 0 = 0 := by simp [η,hD₀]
    have hη (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt η (dη t) t := hDp t ht x
    have hdη (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt dη (ddη t) t :=
      displacement_secondDeriv_of_amplitude (hM t ht) (hUp t ht x) (hη t ht)
    have hODE (t : ℝ) (_ : t ∈ Icc 0 T) : ddη t+H t (η t) = a t • m t := by
      dsimp only [ddη]
      abel
    have hTang (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪m t,η t⟫ = 0 :=
      (mem_transversePlane _ _).1 (hEnd x t ht)
    have h := history_velocity_zero_of_zero_endpoints hT hH hη₀ hzT hη hdη hODE hTang
      (hCoercive η dη hη₀ hη (fun t ht => (hdη t ht).continuousAt.continuousWithinAt)) 0 hFirst
    apply Subtype.ext
    simpa [dη,η,u,hD₀,hU₀] using h
  have hd := (transversePlane_finrank (m 0) (hn 0 hFirst)).trans
    (transversePlane_finrank (m T) (hn T hLast)).symm
  exact ⟨U,D,hU₀,hD₀,hUp,hDp,L.linearEquivOfInjective hi hd,fun _ => rfl⟩

end ChaplyginBlowup.Ray
