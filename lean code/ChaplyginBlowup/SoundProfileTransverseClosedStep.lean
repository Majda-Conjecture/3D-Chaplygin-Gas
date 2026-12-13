import ChaplyginBlowup.SeedTransverseCone
import ChaplyginBlowup.SeedProfileSourceCone
import ChaplyginBlowup.SoundProfileMeanZeroRemainder
import ChaplyginBlowup.SoundProfileClosedSupport
import ChaplyginBlowup.ClosedTransverseProfileForce
import ChaplyginBlowup.RayForcedTransverseEulerian
import ChaplyginBlowup.SoundSlabCorrectionReflection

/-! Solve the transverse step after the actual mean. The projected
source is built from the preceding profiles and that same mean, and
the solution has zero initial data on the original particle flow. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle Ray

set_option maxHeartbeats 28500000 in
theorem exists_transverseProfile_with_closed_material_source {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 2 ≤ n) {Z M : SpaceTime → SoundState} {X Y m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {K : Set Space} (hK : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    let R₀ (w : SpaceTime × ℝ) := profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, m z ≠ 0 ∧ fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    (∀ t ∈ I, ∀ x ∉ K, M (t,x) = 0) →
    EqOn (soundJetLinearizationWithin S Z M) (fun z => -averageOf p (fun θ => F₀ (z,θ))) O →
    ∃ k : SpaceTime × ℝ → Space, ContDiffOn ℝ ∞ k Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => k (z,θ)) p ∧ averageOf p (fun θ => k (z,θ)) = 0) ∧
      (∀ x θ, k ((0,x),θ) = 0) ∧ (∀ w ∈ Ω, ⟪m w.1,k w⟫_ℝ = 0) ∧
      (∀ w ∈ O ×ˢ (univ : Set ℝ), materialDerivative v (fun z => k (z,w.2)) w.1 =
        amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w)-phaseTransverse (m w.1) (R₀ w).fst) ∧
      (∀ L c : ℝ, (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ c) →
        (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0) →
        (∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → M (t,x) = 0) →
        ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, k ((t,x),θ) = 0) ∧
      (∃ R : SoundProfile, ContDiffOn ℝ ∞ R Ω ∧ EqOn R R₀ (O ×ˢ univ) ∧
        (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) ∧
        (∀ t ∈ I, ∀ x ∉ K, ∀ θ, R ((t,x),θ) = 0) ∧
        ∀ w ∈ Ω, fderivWithin ℝ (fun z => k (z,w.2)) S w.1 (1,v w.1) =
          amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w) -
          phaseTransverse (m w.1) (R w).fst) ∧
      ∃ K' : Set Space, IsCompact K' ∧ ∀ t ∈ I, ∀ x ∉ K', ∀ θ, k ((t,x),θ) = 0 := by
  intro I S O Ω v W F₀ R₀ hZ hM hm hNormal hX hY hXY hXdot hProfile hZero hSupport hMs hMean
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSub : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hOS Subset.rfl
  have hNear (z : SpaceTime) (hz : z ∈ O) : S ∈ 𝓝 z := Filter.mem_of_superset (hO.mem_nhds hz) hOS
  have hMn (z : SpaceTime) (hz : z ∈ O) :
      soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) =
        -averageOf p (fun θ => F₀ (z,θ)) := by
    have h := hMean hz
    unfold soundJetLinearizationWithin at h
    simpa only [fderivWithin_of_mem_nhds (hNear z hz)] using h
  have hn' : 1 ≤ n := by omega
  have hnM : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn',le_rfl⟩
  have hW : ContDiffOn ℝ ∞ W Ω := (hM.comp contDiff_fst.contDiffOn (fun w hw => hw.1)).add (hProfile n hnM).1
  have hPer := profileMeanZeroRemainder_periodic hO hn hp (hZ.mono hOS) (hm.mono hOS)
    (V := V) (M := M) (hM.mono hOS) (fun j hj => ((hProfile j hj).1).mono hSub)
    (fun j hj z hz => (hProfile j hj).2 z (hOS hz)) (fun z hz => hZero z (hOS hz)) hMn
  have hR₀ (z : SpaceTime) (hz : z ∈ O) : Function.Periodic (fun θ => R₀ (z,θ)) p ∧
      averageOf p (fun θ => R₀ (z,θ)) = 0 := by
    have he : (fun θ => R₀ (z,θ)) = (fun θ => profileLinearized Z W (z,θ)+
        (profileKnownForce n (m z) V (z,θ)+
          (⟪m z,(W (z,θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,θ)).fst,0))) :=
      funext fun _ => add_assoc _ _ _
    rw [he]
    exact hPer z hz
  have hWS (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) (θ : ℝ) : W ((t,x),θ) = 0 := by
    change M (t,x)+V n ((t,x),θ) = 0
    rw [hMs t ht x hx,hSupport n hnM t ht x hx θ,zero_add]
  obtain ⟨R,hR,hEq,hRP,hRS⟩ := exists_closedProfileSlabRemainder_with_commonSupport hT hp.le hn'
    hK.isClosed hZ hm (fun j hj => (hProfile j hj).1) hW hW hR₀ hSupport
    (fun t ht x hx θ => ⟨hWS t ht x hx θ,hWS t ht x hx θ⟩)
  let F (w : SpaceTime × ℝ) := -(phaseTransverse (m w.1)
    ((R w).fst-averageOf p (fun θ => (R (w.1,θ)).fst)))
  obtain ⟨hF,hFp,hForth,hFoff,hFrep⟩ := closedTransverseProfileForce_properties hT hp hR hm
    (fun z hz => (hNormal z hz).1) (fun z hz => (hRP z hz).1) hRS
  obtain ⟨k,hk,hkp,hk₀,hLaw,K',hK',hkOff⟩ :=
    exists_forcedTransverse_eulerian (F := F) hT hK hX hY hZ.fst hm hXY hXdot hNormal hF hFp hForth hFoff
  have hCone (L c : ℝ) (hc : ∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ c)
      (hVcone : ∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ →
        ∀ θ, V j ((t,x),θ) = 0)
      (hMcone : ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → M (t,x) = 0) :
      ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, k ((t,x),θ) = 0 := by
    have hwc (t : ℝ) (ht : t ∈ I) (x : Space) (hx : L+c*t < ‖x‖) (θ : ℝ) :
        W ((t,x),θ) = 0 := by
      change M (t,x)+V n ((t,x),θ) = 0
      rw [hMcone t ht x hx,hVcone n hnM t ht x hx θ,zero_add]
    have hRc := closedProfileRemainder_zero_outside_cone (V := V) (W := W) (U := W)
      hT hR.continuousOn hEq hVcone (fun t ht x hx θ => ⟨hwc t ht x hx θ,hwc t ht x hx θ⟩)
    apply forcedTransverse_zero_outside_movingCone (F := F) hT hZ.fst hm (fun z hz => (hNormal z hz).1)
      hk (fun t _ x => ⟨Y (t,x),(hXY t x).2⟩) hXdot hc (fun w hw => (hLaw w hw).2) hk₀
    intro t ht x hx θ
    have hz : (t,x) ∈ S := ⟨ht,mem_univ x⟩
    have h := hFrep ((t,x),θ) ⟨hz,mem_univ θ⟩ (hRP (t,x) hz).2
    change F ((t,x),θ) = -(phaseTransverse (m (t,x)) (R ((t,x),θ)).fst) at h
    rw [h,hRc t ht x hx θ]
    simp
  have hSource (w : SpaceTime × ℝ) (hw : w ∈ Ω) :
      fderivWithin ℝ (fun z => k (z,w.2)) S w.1 (1,v w.1) =
        amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w) -
        phaseTransverse (m w.1) (R w).fst := by
    have h := (hLaw w hw).2
    change _ = _ + F w at h
    have hf : F w = -(phaseTransverse (m w.1) (R w).fst) := hFrep w hw (hRP w.1 hw.1).2
    rw [hf,← sub_eq_add_neg] at h
    exact h
  refine ⟨k,hk,hkp,hk₀,(fun w hw => (hLaw w hw).1),?_,hCone,
    ⟨R,hR,hEq,hRP,hRS,hSource⟩,K',hK',hkOff⟩
  intro w hw
  have hw' := hSub hw
  have he : F w = -(phaseTransverse (m w.1) (R₀ w).fst) := by
    have h := hFrep w hw' (hRP w.1 hw'.1).2
    change F w = _ at h
    exact h.trans (congrArg (fun q : SoundState => -(phaseTransverse (m w.1) q.fst)) (hEq hw))
  have h := (hLaw w hw').2
  change fderivWithin ℝ (fun z => k (z,w.2)) S w.1 (1,v w.1) =
    amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w)+F w at h
  rw [fderivWithin_of_mem_nhds (hNear w.1 hw.1),he,← sub_eq_add_neg] at h
  exact h

set_option maxHeartbeats 28500000 in
theorem exists_transverseProfile_onClosedSlab_with_cone {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 2 ≤ n) {Z M : SpaceTime → SoundState} {X Y m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {K : Set Space} (hK : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    let R₀ (w : SpaceTime × ℝ) := profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, m z ≠ 0 ∧ fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    (∀ t ∈ I, ∀ x ∉ K, M (t,x) = 0) →
    EqOn (soundJetLinearizationWithin S Z M) (fun z => -averageOf p (fun θ => F₀ (z,θ))) O →
    ∃ k : SpaceTime × ℝ → Space, ContDiffOn ℝ ∞ k Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => k (z,θ)) p ∧ averageOf p (fun θ => k (z,θ)) = 0) ∧
      (∀ x θ, k ((0,x),θ) = 0) ∧ (∀ w ∈ Ω, ⟪m w.1,k w⟫_ℝ = 0) ∧
      (∀ w ∈ O ×ˢ (univ : Set ℝ), materialDerivative v (fun z => k (z,w.2)) w.1 =
        amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w)-phaseTransverse (m w.1) (R₀ w).fst) ∧
      (∀ L c : ℝ, (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ c) →
        (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0) →
        (∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → M (t,x) = 0) →
        ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, k ((t,x),θ) = 0) ∧
      ∃ K' : Set Space, IsCompact K' ∧ ∀ t ∈ I, ∀ x ∉ K', ∀ θ, k ((t,x),θ) = 0 := by
  intro I S O Ω v W F₀ R₀ hZ hM hm hNormal hX hY hXY hXdot hProfile hZero hSupport hMs hMean
  obtain ⟨k,hk,hp',hi,ho,hl,hc,_,hs⟩ := exists_transverseProfile_with_closed_material_source
    hT hp hn hK hZ hM hm hNormal hX hY hXY hXdot hProfile hZero hSupport hMs hMean
  exact ⟨k,hk,hp',hi,ho,hl,hc,hs⟩

set_option maxHeartbeats 28500000 in
theorem exists_transverseProfile_onClosedSlab {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 2 ≤ n) {Z M : SpaceTime → SoundState} {X Y m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {K : Set Space} (hK : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    let R₀ (w : SpaceTime × ℝ) := profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, m z ≠ 0 ∧ fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    (∀ t ∈ I, ∀ x ∉ K, M (t,x) = 0) →
    EqOn (soundJetLinearizationWithin S Z M) (fun z => -averageOf p (fun θ => F₀ (z,θ))) O →
    ∃ k : SpaceTime × ℝ → Space, ContDiffOn ℝ ∞ k Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => k (z,θ)) p ∧ averageOf p (fun θ => k (z,θ)) = 0) ∧
      (∀ x θ, k ((0,x),θ) = 0) ∧ (∀ w ∈ Ω, ⟪m w.1,k w⟫_ℝ = 0) ∧
      (∀ w ∈ O ×ˢ (univ : Set ℝ), materialDerivative v (fun z => k (z,w.2)) w.1 =
        amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w)-phaseTransverse (m w.1) (R₀ w).fst) ∧
      ∃ K' : Set Space, IsCompact K' ∧ ∀ t ∈ I, ∀ x ∉ K', ∀ θ, k ((t,x),θ) = 0 := by
  intro I S O Ω v W F₀ R₀ hZ hM hm hNormal hX hY hXY hXdot hProfile hZero hSupport hMs hMean
  obtain ⟨k,hk,hp',hi,ho,hl,_,hs⟩ := exists_transverseProfile_onClosedSlab_with_cone
    hT hp hn hK hZ hM hm hNormal hX hY hXY hXdot hProfile hZero hSupport hMs hMean
  exact ⟨k,hk,hp',hi,ho,hl,hs⟩

end ChaplyginBlowup.Acoustic
