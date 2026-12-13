import ChaplyginBlowup.SoundProfileActualAcousticRemainder
import ChaplyginBlowup.SoundProfileClosedLongitudinalStep
import ChaplyginBlowup.SoundProfileActualStageCoefficients

/-! Close an actual finite recursion step from the chosen mean and
transverse solutions. The same transverse field enters the acoustic
components, the angular primitive, and the next Laurent cancellation. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray

set_option maxHeartbeats 14000000 in
theorem exists_actual_closedProfileUpdate_after_transverse
    {T p : ℝ} (hT : 0 < T) (hp : 0 < p) {n N : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {K : Set Space} (hK : IsClosed K) (v b X Y : SpaceTime → Space) (c φ : SpaceTime → ℝ)
    (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (R : SoundProfile) (κ : SpaceTime × ℝ → Space)
    (a : SpaceTime → Space) (f fθ : SpaceTime × ℝ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Ω₀ := O ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let V₀ := Function.update V n (U n)
    let W := V n
    let B (w : SpaceTime × ℝ) : SoundState := (κ w,0)
    let F (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(W w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(U n w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let G := closedProfileKnownForcing T n b V₀
    let read (w : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (U n) w+
      (G w-averageOf p (fun θ => G (w.1,θ)))
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ φ S →
    ContinuousOn X S → ContinuousOn Y S → ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ t ∈ I, ∀ x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ K, c (t,X (t,y)) ≠ 0 ∧ b (t,X (t,y)) ≠ 0) →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => U i (z,θ)) p) →
    (∀ i ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ y ∉ K, ∀ θ, U i ((t,X (t,y)),θ) = 0) →
    (∀ z ∈ S, averageOf p (fun θ => U n (z,θ)) = 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ (M n) z)+soundSpaceOperator (M n z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => F₀ (z,θ))) →
    EqOn R (fun w => profileLinearized Z W w+F w) Ω₀ →
    (∀ z ∈ S, Function.Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) →
    (∀ w ∈ Ω, ⟪b w.1,κ w⟫ = 0) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, κ ((t,X (t,y)),θ) = 0) →
    (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      materialDerivative v (fun x => κ (x,θ)) z =
        amplitudeRhs (velocityJacobian v z) (b z) (κ (z,θ))-phaseTransverse (b z) (R (z,θ)).fst) →
    EqOn b (spatialGradient φ) O → EqOn (materialDerivative v φ) 0 O →
    (∀ z ∈ O, ⟪b z,a z⟫ = 0) →
    (∀ w ∈ Ω₀, V₀ 1 w = (f w • a w.1,0)) →
    (∀ w ∈ Ω₀, profileAngleDerivative (V₀ 1) w = (fθ w • a w.1,0)) →
    (∀ k < n, EqOn (soundProfileCoefficient N k Z φ V₀) 0 Ω₀) →
    ∃ R' : SoundProfile,
      let P (w : SpaceTime × ℝ) := longitudinalProfile p (c w.1) (b w.1) (fun θ => R' (w.1,θ)) w.2
      let Vnext := Function.update (Function.update V₀ n (fun w => W w+B w)) (n+1) P
      ContDiffOn ℝ ∞ R' Ω ∧ EqOn R' (fun w => R w+closedProfileSlowLinearization T Z B w) Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => R' (z,θ)) p ∧ averageOf p (fun θ => R' (z,θ)) = 0) ∧
      (∀ t ∈ I, ∀ y ∉ K, ∀ θ, R' ((t,X (t,y)),θ) = 0) ∧
      (∀ t ∈ I, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
        (R' (z,θ)).fst = phaseLongitudinal (b z) (read (z,θ)).fst+
          (2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (κ (z,θ))) ∧
        (R' (z,θ)).snd = (read (z,θ)).snd+
          (fderiv ℝ (fun x => c (t,x)) z.2 (κ (z,θ))-c z*spatialDivergence (fun x => κ (x,θ)) z)) ∧
      ContDiffOn ℝ ∞ P Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0 ∧
        ∀ θ, (∃ d : ℝ, (P (z,θ)).fst = d • b z) ∧
          (-c z) • soundExchange (b z) (deriv (fun β => P (z,β)) θ)+R' (z,θ) = 0) ∧
      (∀ t ∈ I, ∀ y ∉ K, ∀ θ, P ((t,X (t,y)),θ) = 0) ∧
      ∀ k ≤ n, EqOn (soundProfileCoefficient N k Z φ Vnext) 0 Ω₀ := by
  intro I S O Ω Ω₀ Z V V₀ W B F F₀ G read hv hc hb hφ hX hY hR hκ hXY hNz hFamily hOff hZero hMean
    hRem hκAng hκOrth hκOff hRate hGrad hTransport hOrth hFirst hFirstθ hCancel
  have hZ : ContDiffOn ℝ ∞ Z S := hv.prodMk hc
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSub : Ω₀ ⊆ Ω := prod_mono hOS Subset.rfl
  have hnI : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hV₀n : V₀ n = U n := Function.update_self _ _ _
  let M₀ := Function.update M n 0
  have hV₀ (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (V₀ i) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V₀ i (z,θ)) p := by
    by_cases he : i = n
    · subst i
      rw [hV₀n]
      exact (hFamily n hnI).2
    · rw [show V₀ i = V i from Function.update_of_ne he _ _]
      refine ⟨((hFamily i hi).1.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).add (hFamily i hi).2.1,?_⟩
      intro z hz θ
      exact congrArg (M i z + ·) ((hFamily i hi).2.2 z hz θ)
  have hM₀ (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (M₀ i) S := by
    by_cases he : i = n
    · subst i
      rw [show M₀ n = 0 from Function.update_self _ _ _]
      exact contDiffOn_const
    · rw [show M₀ i = M i from Function.update_of_ne he _ _]
      exact (hFamily i hi).1
  have hOff₀ (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∉ K) (θ : ℝ) :
      V₀ i ((t,X (t,y)),θ) = M₀ i (t,X (t,y)) := by
    by_cases he : i = n
    · subst i
      rw [hV₀n,show M₀ n = 0 from Function.update_self _ _ _]
      exact hOff n hnI t ht y hy θ
    · rw [show V₀ i = V i from Function.update_of_ne he _ _,show M₀ i = M i from Function.update_of_ne he _ _]
      change M i (t,X (t,y))+U i ((t,X (t,y)),θ) = M i (t,X (t,y))
      rw [hOff i hi t ht y hy θ,add_zero]
  have hM := (hFamily n hnI).1
  let W₀ (w : SpaceTime × ℝ) := M n w.1+V₀ n w
  have hW : W₀ = W := by
    funext w
    dsimp only [W₀,W,V]
    rw [hV₀n]
  obtain ⟨R',hR',hRaw,hAng,hOff'⟩ := exists_closedProfileRemainder_after_transverse
    hT hp hn hK Z (M n) b X Y V₀ M₀ κ hZ hM hb hX hY hXY hV₀ hM₀ hOff₀
    (fun z hz => by rw [hV₀n]; exact hZero z hz)
    (fun z hz => by simpa only [hV₀n,F₀] using hMean z hz) hκ hκAng hκOrth hκOff
  have hRead : EqOn R' (fun w => profileLinearized Z (fun z => W z+B z) w+F w) Ω₀ := by
    intro w hw
    have he := hRaw hw
    change R' w = profileLinearized Z (fun z => W₀ z+B z) w+profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(W₀ w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0) at he
    rw [hW,add_assoc] at he
    exact he
  have hWS : ContDiffOn ℝ ∞ W Ω :=
    (hM.comp contDiff_fst.contDiffOn (fun _ h => h.1)).add (hFamily n hnI).2.1
  have hBS : ContDiffOn ℝ ∞ B Ω := hκ.prodMk contDiffOn_const
  have hInc := eqOn_profileRemainder_increment_of_readouts hO Z W B F R R'
    ((hWS.mono hSub).differentiableOn (by simp)) ((hBS.mono hSub).differentiableOn (by simp)) hRem hRead
  have hClosed : EqOn R' (fun w => R w+closedProfileSlowLinearization T Z B w) Ω := by
    have hCl : Ω ⊆ closure Ω₀ := by
      simp only [Ω,Ω₀,S,I,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
    apply EqOn.of_subset_closure (s := Ω₀) (t := Ω) _
      hR'.continuousOn (hR.continuousOn.add
        (closedProfileSlowLinearization_contDiffOn hT Z B hZ hBS).continuousOn) hSub hCl
    intro w hw
    have hNear := Filter.mem_of_superset (hO.mem_nhds hw.1) hOS
    have hNear' := Filter.mem_of_superset ((hO.prod isOpen_univ).mem_nhds hw) hSub
    have he : closedProfileSlowLinearization T Z B w = profileLinearized Z B w := by
      unfold closedProfileSlowLinearization profileLinearized profileSlowJet
      change soundJetResidual (Z w.1) ((fderivWithin ℝ B Ω w).comp
        (ContinuousLinearMap.inl ℝ SpaceTime ℝ))+soundSpaceOperator (B w) (fderivWithin ℝ Z S w.1) = _
      rw [fderivWithin_of_mem_nhds hNear,fderivWithin_of_mem_nhds hNear']
    change R' w = R w+closedProfileSlowLinearization T Z B w
    rw [he]
    exact hInc hw
  have hReadComponents := closedProfile_acousticRemainder_components_of_splitProfiles hT hp hn
    (K := K) v b X c M U R R' κ hv hc hb hX hR.continuousOn hR'.continuousOn hκ
    (fun i hi => ⟨(hFamily i hi).1,(hFamily i hi).2.1⟩)
    (fun z hz θ => by
      change ⟪b z,(V₀ 1 (z,θ)).fst⟫ = 0
      rw [hFirst (z,θ) ⟨hz,mem_univ _⟩]
      simp [inner_smul_right,hOrth z hz])
    (fun t ht y hy => (hNz t ht y hy).2) hMean
    (fun w hw => (hRem hw).trans (add_assoc _ _ _).symm) hInc hRate
  have hLong := profileRemainder_isLongitudinal_on_closedLabels_of_forced_transverse hT v b X c κ R R'
    hv hc hκ hX hb.continuousOn hR'.continuousOn (fun t ht y hy => (hNz t ht y hy).2) hInc hRate
  obtain ⟨hP,hPang,hPoff⟩ := longitudinalProfile_on_closedSlab_with_labelSupport hT hp c b X Y R' hK
    hc hb hY hR' hXY hNz hAng hLong hOff'
  refine ⟨R',hR',hClosed,hAng,hOff',hReadComponents,hP,hPang,hPoff,?_⟩
  rw [← hW]
  apply soundProfileCoefficients_cancel_after_actualStage hO hn hN Z (M n) φ V₀ κ R'
    (fun w => longitudinalProfile p (c w.1) (b w.1) (fun θ => R' (w.1,θ)) w.2) a f fθ
  · intro x hx
    exact ((hφ.mono hOS).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  · exact hTransport
  · intro x hx
    rw [← hGrad hx]
    exact hOrth x hx
  · exact hFirst
  · exact hFirstθ
  · exact hM.mono hOS
  · exact ((hV₀ n hnI).1).mono hSub
  · exact hκ.mono hSub
  · exact hP.mono hSub
  · intro w hw
    rw [← hGrad hw.1]
    exact hκOrth w (hSub hw)
  · intro w hw
    change R' w = profileLinearized Z (fun z => W₀ z+B z) w+
      (profileKnownForce n (spatialGradient φ w.1) V₀ w+
        (⟪spatialGradient φ w.1,(W₀ w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0))
    rw [← hGrad hw.1]
    rw [hW]
    exact hRead hw
  · intro x hx θ
    rw [← hGrad hx]
    exact ((hPang x (hOS hx)).2.2 θ).2
  · exact hCancel

end ChaplyginBlowup.Acoustic
