import ChaplyginBlowup.RayHistoryMinimumOnClosedInterval
import ChaplyginBlowup.RayHistoryEndpointOperator
import ChaplyginBlowup.RayEndpointActivation
import ChaplyginBlowup.RayHistoryBoundaryMinimum

/-! Select the normalized terminal amplitude from the endpoint action
of the actual one-sided coefficient curves on a closed interval. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

/-- The original ray equations and action on a closed history, with the
amplitude exposed so the same path can be continued through activation. -/
def IsTransverseH1History {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (M : ℝ → Space →L[ℝ] Space) (m : ℝ → Space) (Y : Space) (u : ℝ → Space) : Prop :=
  ∃ ξ : ℝ → Space, ∃ w : H1 (E := Space) T,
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

def TransverseH1HistoryWithTerminalAmplitude {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (M : ℝ → Space →L[ℝ] Space) (m : ℝ → Space) (Y : Space) (terminal : Space → Prop) : Prop :=
  ∃ u : ℝ → Space, IsTransverseH1History hT hH M m Y u ∧ terminal (u T)

theorem TransverseH1EndpointMinimum.with_terminal_amplitude
    {T : ℝ} {hT : 0 < T} {H M : ℝ → Space →L[ℝ] Space} {hH : ContinuousOn H (Icc 0 T)}
    {m : ℝ → Space} {Y : Space} (minimum : TransverseH1EndpointMinimum hT hH M m Y)
    {terminal : Space → Prop} (ht : ∀ u, terminal u) :
    TransverseH1HistoryWithTerminalAmplitude hT hH M m Y terminal := by
  obtain ⟨ξ,u,w,initial,last,dξ,du,orth,tr,weak,boundary,unique⟩ := minimum
  exact ⟨u,⟨ξ,w,initial,last,dξ,du,orth,tr,weak,boundary,unique⟩,ht _⟩

set_option maxHeartbeats 10000000 in
theorem exists_transverseHistoryH1_activation_of_closed_rates
    {T Mcap Hcap h C : ℝ} (hT : 0 < T) (hh : 0 < h) (hC : 1 ≤ C)
    (hMcap : 0 ≤ Mcap) (hHcap : 0 ≤ Hcap)
    (price : 11*(T⁻¹+1+Mcap+Real.sqrt Hcap) ≤ C*h)
    {M H : ℝ → Space →L[ℝ] Space} {m : ℝ → Space}
    (hH : ContinuousOn H (Icc 0 T)) (symm : ∀ t ∈ Icc 0 T, (H t).adjoint = H t)
    (hM : ∀ t ∈ Icc 0 T, HasDerivWithinAt M (-(H t+(M t).comp (M t))) (Icc 0 T) t)
    (hm : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc 0 T) t)
    (nonzero : ∀ t ∈ Icc 0 T, m t ≠ 0)
    (coercive : ∀ w : H1 (E := Space) T, trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w)
    (capM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ Mcap) (capH : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ Hcap)
    (p q : Space) (planeP : ⟪m T,p⟫ = 0) (planeQ : ⟪m T,q⟫ = 0)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p,q⟫ = 0)
    (R : Space →L[ℝ] Space) (shear : ∀ x : Space, M T x = (h*⟪p,x⟫) • q+R x)
    (neg : ⟪R p,p⟫ < 0) (small : ‖R‖ ≤ h/(16*(C+1))) :
    ∃ Y : Space, ⟪m T,Y⟫ = 0 ∧ ‖Y‖ ≤ (8*(C+1)*(4*C*(C+1)+1))/h ∧
      TransverseH1HistoryWithTerminalAmplitude hT hH M m Y
        (fun u => ⟪u,q⟫ = 1 ∧ -(8*(C+1)^2) ≤ ⟪u,p⟫ ∧ ⟪u,p⟫ ≤ 0) := by
  obtain ⟨A,eA,dA⟩ := exists_derivExtension_Icc hT hM
  obtain ⟨n,en,dn⟩ := exists_derivExtension_Icc hT hm
  have dA' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt A (-(H t+(A t).comp (A t))) t := by
    rw [eA ht]
    exact dA t ht
  have dn' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt n (-((A t).adjoint (n t))) t := by
    rw [eA ht,en ht]
    exact dn t ht
  have last : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  obtain ⟨V,paths,hVSym,hVBound⟩ := exists_bounded_historyEndpointOperator hT hMcap hHcap hH
    symm dA' dn' (fun t ht => en ht ▸ nonzero t ht) coercive
    (fun t ht => by rw [eA ht]; exact capM t ht) capH
  let p₀ : transversePlane (n T) := ⟨p,by change ⟪n T,p⟫ = 0; rwa [en last]⟩
  let q₀ : transversePlane (n T) := ⟨q,by change ⟪n T,q⟫ = 0; rwa [en last]⟩
  have form (y : transversePlane (n T)) :
      0 ≤ ⟪V y,(y : Space)⟫ ∧ ⟪V y,(y : Space)⟫ ≤ C*h*‖(y : Space)‖^2 :=
    ⟨(hVBound y).1,(hVBound y).2.trans (mul_le_mul_of_nonneg_right price (sq_nonneg _))⟩
  have atT (x : Space) : A T x = (h*⟪p,x⟫) • q+R x := by rw [eA last]; exact shear x
  obtain ⟨Y,hY,qNorm,pLow,pHigh⟩ := exists_endpoint_activation_from_action V (A T) R p₀ q₀ hh hC
    hp hq hpq hVSym form atT neg small
  obtain ⟨ξ,u,w,initial,terminal,dξ,du,orth,tr,weak,value,boundary,_,_⟩ := paths Y
  have amp : V Y-A T (Y : Space) = u T := by rw [value,add_sub_cancel_left]
  rw [amp] at qNorm pLow pHigh
  have hOrth (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪m t,ξ t⟫ = 0 ∧ ⟪m t,u t⟫ = 0 := by
    simpa only [en ht] using orth t ht
  have hBoundary (η : H1 (E := Space) T) (left : trace hT η (leftEndpoint hT.le) = 0)
      (tangent : ∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) :
      historyForm hT hH w η = ⟪V Y,trace hT η (rightEndpoint hT.le)⟫ :=
    boundary η left (fun t => by rw [en t.property]; exact tangent t)
  refine ⟨Y,?_,hY,u,⟨ξ,w,initial,terminal,fun t ht => ?_,fun t ht => ?_,hOrth,tr,?_,?_,?_⟩,
    ⟨qNorm,pLow,pHigh⟩⟩
  · rw [← en last]
    exact Y.property
  · simpa only [eA ht] using dξ t ht
  · simpa only [eA ht,en ht] using du t ht
  · filter_upwards [weak,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hw ht
    rwa [eA (Ioc_subset_Icc_self ht)] at hw
  · intro η left tangent
    rw [← eA last,← value]
    exact hBoundary η left tangent
  intro η left right tangent
  exact historyForm_minimum_of_boundary hT hH symm coercive m w
    ((tr (leftEndpoint hT.le)).trans initial)
    (fun t => (congrArg (fun y : Space => ⟪m t,y⟫) (tr t)).trans (hOrth t t.property).1)
    (V Y) hBoundary η left
    (right.trans ((tr (rightEndpoint hT.le)).trans terminal).symm) tangent

end ChaplyginBlowup.Ray
