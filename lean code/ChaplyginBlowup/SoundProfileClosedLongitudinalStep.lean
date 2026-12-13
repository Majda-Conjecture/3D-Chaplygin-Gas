import ChaplyginBlowup.SoundProfileRemainderAfterTransverse
import ChaplyginBlowup.SoundProfileLongitudinalityAfterTransverse
import ChaplyginBlowup.SoundProfileLongitudinalWithLabelSupport

/-! Once the transverse equation is solved for the actual pre-transverse
remainder, the next acoustic profile is its prescribed angular primitive. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 5300000 in
theorem exists_closedProfileNextLongitudinal_of_forced_transverse {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) {K : Set Space} (hK : IsClosed K)
    (v m X Y : SpaceTime → Space) (c : SpaceTime → ℝ) (M : SpaceTime → SoundState)
    (V : ℕ → SoundProfile) (A : ℕ → SpaceTime → SoundState)
    (R : SoundProfile) (κ : SpaceTime × ℝ → Space) :
    let I := Icc (0:ℝ) T
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let B (w : SpaceTime × ℝ) : SoundState := (κ w,0)
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (inner ℝ (m w.1) (V n w).fst • (profileAngleDerivative (V 1) w).fst,0)
    let F (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (inner ℝ (m w.1) (W w).fst • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ m S →
    ContinuousOn X S → ContinuousOn Y S →
    (∀ t ∈ I, ∀ x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ K, c (t,X (t,y)) ≠ 0 ∧ m (t,X (t,y)) ≠ 0) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (A j) S) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ y ∉ K, ∀ θ,
      V j ((t,X (t,y)),θ) = A j (t,X (t,y))) →
    (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => F₀ (z,θ))) →
    EqOn R (fun w => profileLinearized Z W w+F w) (O ×ˢ univ) →
    ContDiffOn ℝ ∞ κ Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) →
    (∀ w ∈ Ω, inner ℝ (m w.1) (κ w) = 0) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, κ ((t,X (t,y)),θ) = 0) →
    (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      materialDerivative v (fun x => κ (x,θ)) z =
        Ray.amplitudeRhs (velocityJacobian v z) (m z) (κ (z,θ))-
          phaseTransverse (m z) (R (z,θ)).fst) →
    ∃ R' : SoundProfile, ContDiffOn ℝ ∞ R' Ω ∧ EqOn R' (fun w => R w+profileLinearized Z B w) (O ×ˢ univ) ∧
      (∀ t ∈ I, ∀ y ∉ K, ∀ θ, R' ((t,X (t,y)),θ) = 0) ∧
      let P (w : SpaceTime × ℝ) := longitudinalProfile p (c w.1) (m w.1) (fun θ => R' (w.1,θ)) w.2
      ContDiffOn ℝ ∞ P Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0 ∧
        ∀ θ, (∃ b : ℝ, (P (z,θ)).fst = b • m z) ∧
          (-c z) • soundExchange (m z) (deriv (fun β => P (z,β)) θ)+R' (z,θ) = 0) ∧
      ∀ t ∈ I, ∀ y ∉ K, ∀ θ, P ((t,X (t,y)),θ) = 0 := by
  intro I O S Ω Z W B F₀ F hv hc hM hm hX hY hXY hNz hV hA hOsc hZero hMean hR hκ hκAng hκOrth hκOff hRate
  have hZ : ContDiffOn ℝ ∞ Z S := hv.prodMk hc
  obtain ⟨R',hR',hRead,hPer,hOff⟩ := exists_closedProfileRemainder_after_transverse hT hp hn hK Z M m X Y V A κ
    hZ hM hm hX hY hXY hV hA hOsc hZero hMean hκ hκAng hκOrth hκOff
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hOS' : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hOS Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hW : ContDiffOn ℝ ∞ W Ω :=
    (hM.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)).add
      (hV n (Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans hn,le_rfl⟩)).1
  have hB : ContDiffOn ℝ ∞ B Ω := hκ.prodMk contDiffOn_const
  have hAfter : EqOn R' (fun w => profileLinearized Z (fun z => W z+B z) w+F w) (O ×ˢ univ) := by
    intro w hw
    refine (hRead hw).trans ?_
    change profileLinearized Z (fun z => W z+B z) w+profileKnownForce n (m w.1) V w+
      (inner ℝ (m w.1) (W w).fst • (profileAngleDerivative (V 1) w).fst,0) = _
    exact add_assoc _ _ _
  have hInc := eqOn_profileRemainder_increment_of_readouts hO Z W B F R R'
    ((hW.mono hOS').differentiableOn (by simp)) ((hB.mono hOS').differentiableOn (by simp)) hR hAfter
  have hLong := profileRemainder_isLongitudinal_on_closedLabels_of_forced_transverse hT v m X c κ R R'
    hv hc hκ hX hm.continuousOn hR'.continuousOn (fun t ht y hy => (hNz t ht y hy).2) hInc hRate
  exact ⟨R',hR',hInc,hOff,longitudinalProfile_on_closedSlab_with_labelSupport hT hp c m X Y R' hK
    hc hm hY hR' hXY hNz hPer hLong hOff⟩

end ChaplyginBlowup.Acoustic
