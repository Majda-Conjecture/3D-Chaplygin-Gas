import ChaplyginBlowup.RayHistoryH1Endpoint
import ChaplyginBlowup.ClosedIntervalDerivExtension

/-! The transverse endpoint problem with the physical coefficients'
one-sided time derivatives on a closed interval. -/

noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

/-- The two ray equations, traces, boundary action, and unique minimum
over the actual transverse Sobolev paths ending at the prescribed displacement. -/
def TransverseH1EndpointMinimum {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (M : ℝ → Space →L[ℝ] Space) (m : ℝ → Space) (Y : Space) : Prop :=
  ∃ ξ u : ℝ → Space, ∃ w : H1 (E := Space) T,
    ξ 0 = 0 ∧ ξ T = Y ∧
    (∀ t ∈ Icc 0 T, HasDerivAt ξ (M t (ξ t)+u t) t) ∧
    (∀ t ∈ Icc 0 T, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t) ∧
    (∀ t ∈ Icc 0 T, ⟪m t,ξ t⟫ = 0 ∧ ⟪m t,u t⟫ = 0) ∧
    (∀ t : Icc (0:ℝ) T, trace hT w t = ξ t) ∧
    ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T] (fun t => M t (ξ t)+u t) ∧
    (∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
      (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
      historyForm hT hH w η = ⟪M T Y+u T,trace hT η (rightEndpoint hT.le)⟫) ∧
    ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
      trace hT η (rightEndpoint hT.le) = Y →
      (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
      historyForm hT hH w w ≤ historyForm hT hH η η ∧
        (historyForm hT hH η η = historyForm hT hH w w ↔ η = w)

theorem exists_transverseHistoryH1_minimizer_of_closed_rates {T : ℝ} (hT : 0 < T)
    {M H : ℝ → Space →L[ℝ] Space} {m : ℝ → Space}
    (hH : ContinuousOn H (Icc 0 T)) (symm : ∀ t ∈ Icc 0 T, (H t).adjoint = H t)
    (hM : ∀ t ∈ Icc 0 T, HasDerivWithinAt M (-(H t+(M t).comp (M t))) (Icc 0 T) t)
    (hm : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc 0 T) t)
    (nonzero : ∀ t ∈ Icc 0 T, m t ≠ 0)
    (coercive : ∀ w : H1 (E := Space) T, trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w)
    (Y : Space) (plane : ⟪m T,Y⟫ = 0) :
    TransverseH1EndpointMinimum hT hH M m Y := by
  obtain ⟨A,eA,dA⟩ := exists_derivExtension_Icc hT hM
  obtain ⟨n,en,dn⟩ := exists_derivExtension_Icc hT hm
  have dA' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt A (-(H t+(A t).comp (A t))) t := by
    rw [eA ht]
    exact dA t ht
  have dn' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt n (-((A t).adjoint (n t))) t := by
    rw [eA ht,en ht]
    exact dn t ht
  have last : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  obtain ⟨ξ,u,w,initial,terminal,dξ,du,orth,tr,weak,boundary,minimum⟩ :=
    exists_transverseHistoryH1_minimizer hT hH symm dA' dn' (fun t ht => en ht ▸ nonzero t ht)
      coercive Y (by rwa [en last])
  refine ⟨ξ,u,w,initial,terminal,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_,tr,?_,?_,?_⟩
  · simpa only [eA ht] using dξ t ht
  · simpa only [eA ht,en ht] using du t ht
  · simpa only [en ht] using orth t ht
  · filter_upwards [weak,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hw ht
    rwa [eA (Ioc_subset_Icc_self ht)] at hw
  · intro η zero tangent
    simpa only [eA last] using boundary η zero (fun t => by rw [en t.property]; exact tangent t)
  · intro η zero right tangent
    exact minimum η zero right (fun t => by rw [en t.property]; exact tangent t)

end ChaplyginBlowup.Ray
