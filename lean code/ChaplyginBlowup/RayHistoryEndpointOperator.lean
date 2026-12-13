import ChaplyginBlowup.RayHistoryH1Endpoint
import ChaplyginBlowup.RayHistoryComparisonBound

/-! One linear endpoint operator is built from the common ray ODE evolution
and its endpoint isomorphism. Its quadratic bound is supplied by actual H¹
comparison paths, not assumed as data of the endpoint operator. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

set_option maxHeartbeats 3000000 in
theorem exists_bounded_historyEndpointOperator {T A B : ℝ} (hT : 0 < T)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {M H : ℝ → Space →L[ℝ] Space} {m : ℝ → Space}
    (hH : ContinuousOn H (Icc 0 T))
    (hSym : ∀ t ∈ Icc 0 T, (H t).adjoint = H t)
    (hM : ∀ t ∈ Icc 0 T, HasDerivAt M (-(H t+(M t).comp (M t))) t)
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (-((M t).adjoint (m t))) t)
    (hn : ∀ t ∈ Icc 0 T, m t ≠ 0)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w)
    (hMBound : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ A)
    (hHBound : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ B) :
    ∃ V : transversePlane (m T) →ₗ[ℝ] Space,
      (∀ y : transversePlane (m T), ∃ ξ u : ℝ → Space, ∃ w : H1 (E := Space) T,
        ξ 0 = 0 ∧ ξ T = (y : Space) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt ξ (M t (ξ t)+u t) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t) ∧
        (∀ t ∈ Icc 0 T, ⟪m t, ξ t⟫ = 0 ∧ ⟪m t, u t⟫ = 0) ∧
        (∀ t : Icc (0 : ℝ) T, trace hT w t = ξ t) ∧
        ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T] (fun t => M t (ξ t)+u t) ∧
        V y = M T (y : Space)+u T ∧
        (∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
          (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) →
          historyForm hT hH w η = ⟪V y, trace hT η (rightEndpoint hT.le)⟫) ∧
        0 ≤ historyForm hT hH w w ∧
        historyForm hT hH w w ≤ 11*(T⁻¹+1+A+Real.sqrt B)*‖(y : Space)‖^2) ∧
      (∀ x y : transversePlane (m T), ⟪V x, (y : Space)⟫ = ⟪V y, (x : Space)⟫) ∧
      ∀ y : transversePlane (m T), 0 ≤ ⟪V y, (y : Space)⟫ ∧
        ⟪V y, (y : Space)⟫ ≤ 11*(T⁻¹+1+A+Real.sqrt B)*‖(y : Space)‖^2 := by
  have hClassical : ∀ η dη : ℝ → Space, η 0 = 0 →
      (∀ t ∈ Icc 0 T, HasDerivAt η (dη t) t) →
      ContinuousOn dη (Icc 0 T) →
      (1/2:ℝ) * (∫ t in 0..T, ‖dη t‖^2) ≤
        ∫ t in 0..T, ⟪dη t, dη t⟫-⟪H t (η t), η t⟫ := by
    intro η dη hη₀ hη hdη
    have hcη : ContinuousOn η (Icc 0 T) :=
      fun t ht => (hη t ht).continuousAt.continuousWithinAt
    obtain ⟨w, _, hwDeriv, hwTrace⟩ := exists_timeTestGraph hT hcη hdη hη
    have h := hCoercive w ((hwTrace (leftEndpoint hT.le)).trans hη₀)
    rw [historyForm_eq_classical hT hH hdη w hwTrace hwDeriv, hwDeriv,
      timeL2_norm_sq_of_ae hT.le (continuousTimeL2_ae hdη)] at h
    simpa only [real_inner_self_eq_norm_sq] using h
  obtain ⟨U, D, hU₀, hD₀, hU, hD, e, he⟩ :=
    exists_transverseHistoryEndpoint hT hH hM hm hn hClassical
  let S : transversePlane (m T) →ₗ[ℝ] Space :=
    (transversePlane (m 0)).subtype.comp e.symm.toLinearMap
  let V : transversePlane (m T) →ₗ[ℝ] Space :=
    (M T).toLinearMap.comp (transversePlane (m T)).subtype+(U T).toLinearMap.comp S
  have paths (y : transversePlane (m T)) :
      ∃ ξ u : ℝ → Space, ∃ w : H1 (E := Space) T,
        ξ 0 = 0 ∧ ξ T = (y : Space) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt ξ (M t (ξ t)+u t) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t) ∧
        (∀ t ∈ Icc 0 T, ⟪m t, ξ t⟫ = 0 ∧ ⟪m t, u t⟫ = 0) ∧
        (∀ t : Icc (0 : ℝ) T, trace hT w t = ξ t) ∧
        ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T] (fun t => M t (ξ t)+u t) ∧
        V y = M T (y : Space)+u T ∧
        (∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
          (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) →
          historyForm hT hH w η = ⟪V y, trace hT η (rightEndpoint hT.le)⟫) ∧
        0 ≤ historyForm hT hH w w ∧
        historyForm hT hH w w ≤ 11*(T⁻¹+1+A+Real.sqrt B)*‖(y : Space)‖^2 := by
    let x := e.symm y
    let ξ (t : ℝ) := D t (x : Space)
    let u (t : ℝ) := U t (x : Space)
    let dξ (t : ℝ) := M t (ξ t)+u t
    let a (t : ℝ) := 2*⟪m t, M t (u t)⟫/‖m t‖^2
    let ddξ (t : ℝ) := -(H t (ξ t))+a t • m t
    have hξ₀ : ξ 0 = 0 := by simp only [ξ, hD₀, zero_apply]
    have hξT : ξ T = (y : Space) := (he x).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))
    have hu₀ : ⟪m 0, u 0⟫ = 0 := by
      simpa only [u, hU₀, id_apply] using (mem_transversePlane _ _).mp x.property
    have hξ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt ξ (dξ t) t := hD t ht x
    have hu (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t := hU t ht x
    have hdξ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt dξ (ddξ t) t :=
      displacement_secondDeriv_of_amplitude (hM t ht) (hu t ht) (hξ t ht)
    have hcM : ContinuousOn M (Icc 0 T) :=
      fun t ht => (hM t ht).continuousAt.continuousWithinAt
    have hcm : ContinuousOn m (Icc 0 T) :=
      fun t ht => (hm t ht).continuousAt.continuousWithinAt
    have hcu : ContinuousOn u (Icc 0 T) :=
      fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hcξ : ContinuousOn ξ (Icc 0 T) :=
      fun t ht => (hξ t ht).continuousAt.continuousWithinAt
    have hca : ContinuousOn a (Icc 0 T) :=
      (continuousOn_const.mul (hcm.inner (hcM.clm_apply hcu))).div (hcm.norm.pow 2)
        (fun t ht => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn t ht)))
    have hcddξ : ContinuousOn ddξ (Icc 0 T) := (hH.clm_apply hcξ).neg.add (hca.smul hcm)
    have hNormal (t : ℝ) (_ : t ∈ Icc 0 T) : ddξ t+H t (ξ t) = a t • m t := by
      dsimp only [ddξ]
      abel
    have hξTang := displacement_tangent_of_amplitude hξ₀ hu₀ hn hm hu hξ
    have huTang (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪m t, u t⟫ = 0 :=
      (inner_constant M m u hn (fun s hs => (hm s hs).hasDerivWithinAt)
        (fun s hs => (hu s hs).hasDerivWithinAt) ht).trans hu₀
    obtain ⟨w, hwTrace, hwDeriv, hwBoundary, hwMinimum⟩ :=
      exists_historyH1_minimizer_of_normal_equation hT hH hSym hCoercive hξ₀ hξ hdξ hcddξ
        hNormal hξTang
    have hw₀ : trace hT w (leftEndpoint hT.le) = 0 :=
      (hwTrace (leftEndpoint hT.le)).trans hξ₀
    obtain ⟨η, hη₀, hηT, hηTang, hηBound⟩ :=
      exists_ray_history_comparison hT hA hB hcM hH hm hn hMBound hHBound
        (y : Space) ((mem_transversePlane _ _).mp y.property)
    have hUpper := (hwMinimum η hη₀ (hηT.trans hξT.symm) hηTang).1.trans hηBound
    have hNonneg : 0 ≤ historyForm hT hH w w :=
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (sq_nonneg _)).trans (hCoercive w hw₀)
    refine ⟨ξ, u, w, hξ₀, hξT, hξ, hu, fun t ht => ⟨hξTang t ht, huTang t ht⟩,
      hwTrace, ?_, rfl, ?_, hNonneg, hUpper⟩
    · rw [hwDeriv]
      exact continuousTimeL2_ae
        (show ContinuousOn dξ (Icc 0 T) from fun t ht => (hdξ t ht).continuousAt.continuousWithinAt)
    · intro η hη₀ hηTang
      have h := hwBoundary η hη₀ hηTang
      change historyForm hT hH w η = ⟪M T (ξ T)+u T, trace hT η (rightEndpoint hT.le)⟫ at h
      rw [hξT] at h
      exact h
  refine ⟨V, paths, ?_, ?_⟩
  · intro x y
    obtain ⟨ξx, ux, wx, hx₀, hxT, _, _, hxTang, hxTrace, _, _, hxBoundary, _, _⟩ := paths x
    obtain ⟨ξy, uy, wy, hy₀, hyT, _, _, hyTang, hyTrace, _, _, hyBoundary, _, _⟩ := paths y
    have hx := hxBoundary wy ((hyTrace (leftEndpoint hT.le)).trans hy₀)
      (fun t => by rw [hyTrace]; exact (hyTang t t.property).1)
    have hy := hyBoundary wx ((hxTrace (leftEndpoint hT.le)).trans hx₀)
      (fun t => by rw [hxTrace]; exact (hxTang t t.property).1)
    rw [hyTrace (rightEndpoint hT.le)] at hx
    rw [hxTrace (rightEndpoint hT.le)] at hy
    change historyForm hT hH wx wy = ⟪V x, ξy T⟫ at hx
    change historyForm hT hH wy wx = ⟪V y, ξx T⟫ at hy
    rw [hyT] at hx
    rw [hxT] at hy
    exact hx.symm.trans ((historyForm_symm hT hH hSym wx wy).trans hy)
  · intro y
    obtain ⟨ξ, u, w, hξ₀, hξT, _, _, hTang, hwTrace, _, _, hBoundary, hNonneg, hUpper⟩ := paths y
    have h := hBoundary w ((hwTrace (leftEndpoint hT.le)).trans hξ₀)
      (fun t => by rw [hwTrace]; exact (hTang t t.property).1)
    rw [hwTrace (rightEndpoint hT.le)] at h
    change historyForm hT hH w w = ⟪V y, ξ T⟫ at h
    rw [hξT] at h
    exact ⟨h ▸ hNonneg, h ▸ hUpper⟩

end ChaplyginBlowup.Ray
