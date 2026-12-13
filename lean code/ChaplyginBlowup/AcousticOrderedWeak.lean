import ChaplyginBlowup.AcousticOrderedEquations
import ChaplyginBlowup.AcousticSourceWork
import ChaplyginBlowup.AcousticTimeExtension

/-! Write the smooth higher-order acoustic equations in weak form.
Since the test functions have compact support in the open time interval, only interior smoothness is needed. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

private theorem mul_test_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} (hO : IsOpen O) {u : SpaceTime → E} {φ : SpaceTime → ℝ}
    (hu : ContDiffOn ℝ ∞ u O) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ O) :
    ContDiff ℝ ∞ (fun z => φ z • u z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ O
  · exact hφ.contDiffAt.smul (hu.contDiffAt (hO.mem_nhds hz))
  · have hn : z ∈ (tsupport φ)ᶜ := fun hz' => hz (hs hz')
    have he : (fun w => φ w • u w) =ᶠ[𝓝 z] (fun _ => 0) :=
      Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds hn) (fun w hw => by
        have he := Function.notMem_support.mp (fun hw' => hw (subset_tsupport φ hw'))
        change φ w • u w = 0
        simp only [he,zero_smul])
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem directional_integral_zero (d : SpaceTime) {u : SpaceTime → ℝ}
    (hu : ContDiff ℝ ∞ u) (hK : HasCompactSupport u) :
    Integrable (directional d u) volume ∧ (∫ z, directional d u z) = 0 := by
  have hD : Integrable (fun z : SpaceTime => fderiv ℝ u z d) volume :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hK.fderiv_apply ℝ d)
  refine ⟨hD, ?_⟩
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := d)
    (f := fun _ : SpaceTime => (1:ℝ)) (g := u) (by simp)
    (by simpa only [one_mul] using hD)
    (by simpa only [one_mul] using hu.continuous.integrable_of_hasCompactSupport hK)
    (fun z _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)
  simpa [directional] using e

/-- Classical-to-weak passage in the interior with no global smooth extension
and no spatial support requirement on the solution or its flux. -/
theorem WeakBalanceOn.of_smooth {I : Set ℝ} (hI : IsOpen I)
    {u b : SpaceTime → ℝ} {A : SpaceTime → Space}
    (hu : ContDiffOn ℝ ∞ u (I ×ˢ (univ : Set Space)))
    (hA : ContDiffOn ℝ ∞ A (I ×ˢ (univ : Set Space)))
    (h : EqOn (timePartial u) (fun z => spatialDivergence A z + b z) (I ×ˢ (univ : Set Space))) :
    WeakBalanceOn I u A b := by
  intro φ hφ hK hs
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  have hsO : tsupport φ ⊆ O := fun z hz => ⟨hs hz,mem_univ _⟩
  let U (z : SpaceTime) := φ z * u z
  let V (z : SpaceTime) := φ z • A z
  have hU : ContDiff ℝ ∞ U := mul_test_contDiff hO hu hφ hsO
  have hV : ContDiff ℝ ∞ V := mul_test_contDiff hO hA hφ hsO
  have hUK : HasCompactSupport U := hK.mul_right
  have hVK : HasCompactSupport V := hK.smul_right
  let v (i : Fin 3) (z : SpaceTime) := V z i
  let T := directional ((1,0) : SpaceTime) U
  let S (i : Fin 3) := directional (spatialDirection i) (v i)
  have hvc (i : Fin 3) : ContDiff ℝ ∞ (v i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hV
  have hvs (i : Fin 3) : HasCompactSupport (v i) :=
    hVK.comp_left (g := fun y : Space => y i) rfl
  have hzeroT := directional_integral_zero ((1,0) : SpaceTime) hU hUK
  have hzeroS (i : Fin 3) := directional_integral_zero (spatialDirection i) (hvc i) (hvs i)
  have hintS : Integrable (fun z => ∑ i : Fin 3, S i z) volume :=
    integrable_finsetSum _ (fun i _ => (hzeroS i).1)
  have hDiv (z : SpaceTime) : spatialDivergence V z = ∑ i : Fin 3, S i z := by
    rw [spatialDivergence, divergence_spatial_eq (hV.differentiable (by simp) z)]
    apply Finset.sum_congr rfl
    intro i _
    exact (directional_map (EuclideanSpace.proj i) (spatialDirection i)
      (hV.differentiable (by simp) z)).symm
  have he : balanceTest u A b φ = fun z => T z - ∑ i : Fin 3, S i z := by
    funext z
    change balanceTest u A b φ z = T z - ∑ i : Fin 3, S i z
    rw [← hDiv]
    by_cases hz : z ∈ O
    · have huz := (hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      have hAz := (hA.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      have hφz := hφ.differentiable (by simp) z
      have hT : T z = φ z * timePartial u z + u z * timePartial φ z := by
        change fderiv ℝ (fun w => φ w * u w) z (1,0) = _
        rw [fderiv_fun_mul hφz huz]
        rfl
      obtain ⟨t,x⟩ := z
      have hdφ : HasFDerivAt (fun y : Space => φ (t,y))
          ((fderiv ℝ φ (t,x)).comp (inr ℝ ℝ Space)) x :=
        hφz.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
      have hdA : DifferentiableAt ℝ (fun y : Space => A (t,y)) x :=
        (hAz.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).differentiableAt
      have hD : spatialDivergence V (t,x) = φ (t,x)*spatialDivergence A (t,x) +
          ⟪A (t,x),spatialGradient φ (t,x)⟫ := by
        change divergence (fun y : Space => φ (t,y) • A (t,y)) x = _
        rw [divergence_scalar_velocity hdφ.differentiableAt hdA, hdφ.fderiv,
          real_inner_comm (spatialGradient φ (t,x)) (A (t,x)), spatialGradient_inner hφz]
        rfl
      rw [hT, hD, h hz, balanceTest]
      dsimp only
      ring
    · have hφout : z ∉ tsupport φ := fun hz' => hz (hsO hz')
      have hφ₀ := Function.notMem_support.mp (fun hz' => hφout (subset_tsupport φ hz'))
      have hφD : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hφout
      have hUn : z ∉ tsupport U := fun hz' => hφout (tsupport_mul_subset_left hz')
      have hVn : z ∉ tsupport V := fun hz' => hφout (tsupport_smul_subset_left φ A hz')
      have hD : spatialDivergence V z = 0 := by
        rw [spatialDivergence, divergence_spatial_eq (hV.differentiable (by simp) z),
          fderiv_of_notMem_tsupport ℝ hVn]
        simp
      have hQ : T z = 0 := by
        change fderiv ℝ U z (1,0) = _
        rw [fderiv_of_notMem_tsupport ℝ hUn]
        rfl
      simp [balanceTest,timePartial,spatialGradient,hφ₀,hφD,hD,hQ]
  rw [he]
  exact ⟨hzeroT.1.sub hintS, by
    rw [integral_sub hzeroT.1 hintS, hzeroT.2, integral_finsetSum _ (fun i _ => (hzeroS i).1)]
    simp only [fun i => (hzeroS i).2, Finset.sum_const_zero, sub_zero]⟩

/-- A smooth solution on the open time interval gives the ordered acoustic
family used by the weak energy estimate. Both fluxes use the actual
derivatives of the original potential and scalar field. -/
theorem ordered_weak_acoustic_equations {I : Set ℝ} (hI : IsOpen I) (ds : List SpaceTime)
    {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space} :
    let O := I ×ˢ (univ : Set Space)
    let A := fun z => scalarFluxMap (c z) (v z)
    let J := fun z => vectorFluxMap (c z) (v z)
    let W := fun z => (p z, spatialGradient ψ z)
    let U := Variables.ofFields (orderedDerivative ds p) (orderedDerivative ds ψ)
    let fI := fun z => orderedDerivative ds f z + orderedCommutator ds A W z
    let GI := fun z => orderedDerivative ds G z + spatialDivergence (orderedCommutator ds J W) z
    ContDiffOn ℝ ∞ c O → (∀ z ∈ O, c z ≠ 0) → ContDiffOn ℝ ∞ v O →
    ContDiffOn ℝ ∞ p O → ContDiffOn ℝ ∞ ψ O → ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ G O →
    EqOn (timePartial ψ) (fun z => scalarFlux (c z) (v z) (spatialGradient ψ z) (p z) + f z) O →
    EqOn (timePartial p) (fun z =>
      spatialDivergence (fun w => vectorFlux (c w) (v w) (spatialGradient ψ w) (p w)) z + G z) O →
    WeakBalanceOn I U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) GI ∧
    WeakBalanceOn I U.potential 0 (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z) + fI z) := by
  intro O A J W U fI GI hc hc₀ hv hp hψ hf hG hφ hπ
  have hO : IsOpen O := hI.prod isOpen_univ
  have hEq := ordered_acoustic_equations hO ds hc hc₀ hv hψ hp hf hG hφ hπ
  have hpI : ContDiffOn ℝ ∞ U.p O := orderedDerivative_contDiffOn hO ds hp
  have hψI : ContDiffOn ℝ ∞ U.potential O := orderedDerivative_contDiffOn hO ds hψ
  let WI := fun z => (U.p z, spatialGradient U.potential z)
  have hWI : ContDiffOn ℝ ∞ WI O := hpI.prodMk (spatialGradient_contDiffOn hO hψI)
  have hQ : EqOn (spatialGradient U.potential) U.q O := by
    rintro ⟨t,x⟩ hz
    exact spatialGradient_slice ((hψI.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
  have hP : WeakBalanceOn I U.p (fun z => J z (WI z)) GI :=
    WeakBalanceOn.of_smooth hI hpI ((vectorFluxMap_contDiffOn hc hc₀ hv).clm_apply hWI) hEq.2
  have hW : WeakBalanceOn I U.potential 0 (fun z => A z (WI z) + fI z) := by
    apply WeakBalanceOn.of_smooth hI hψI contDiffOn_const
    intro z hz
    have hz₀ : spatialDivergence (0 : SpaceTime → Space) z = 0 := by
      change divergence (fun _ : Space => (0 : Space)) z.2 = 0
      simp [divergence]
    change timePartial U.potential z = spatialDivergence 0 z + (A z (WI z) + fI z)
    rw [hz₀,zero_add]
    exact hEq.1 hz
  refine ⟨hP.congr_time (fun _ _ => rfl) ?_ (fun _ _ => rfl),
    hW.congr_time (fun _ _ => rfl) (fun _ _ => rfl) ?_⟩
  · intro z hz
    change vectorFlux (c z) (v z) (spatialGradient U.potential z) (U.p z) = _
    rw [hQ (show z ∈ O from ⟨hz, mem_univ _⟩)]
  · intro z hz
    change scalarFlux (c z) (v z) (spatialGradient U.potential z) (U.p z) + fI z = _
    rw [hQ (show z ∈ O from ⟨hz, mem_univ _⟩)]

end ChaplyginBlowup.Acoustic
