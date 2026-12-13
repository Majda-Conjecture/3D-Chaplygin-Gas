import ChaplyginBlowup.SoundProfilePretransverseAcousticReadout
import ChaplyginBlowup.LongitudinalRemainderOnMovingLabels

/-! Read the source of the next longitudinal profile from the same
mean and transverse equations. In particular, its derivatives need one
additional slow derivative of the incoming longitudinal profile and
only spatial derivatives of the transverse solution. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray

set_option maxHeartbeats 8000000 in
theorem closedProfile_acousticRemainder_components_of_splitProfiles {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) {K : Set Space}
    (v b X : SpaceTime → Space) (c : SpaceTime → ℝ) (M : ℕ → SpaceTime → SoundState)
    (U : ℕ → SoundProfile) (R R' : SoundProfile) (κ : SpaceTime × ℝ → Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let V₀ := Function.update V n (U n)
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(U n w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let rem (w : SpaceTime × ℝ) := profileLinearized Z (V n) w+profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(V n w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let B (w : SpaceTime × ℝ) : SoundState := (κ w,0)
    let G := closedProfileKnownForcing T n b V₀
    let read (w : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (U n) w +
      (G w-averageOf p (fun β => G (w.1,β)))
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S →
    ContinuousOn X S → ContinuousOn R Ω → ContinuousOn R' Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ z ∈ O, ∀ θ, ⟪b z,(V₀ 1 (z,θ)).fst⟫ = 0) →
    (∀ t ∈ I, ∀ y ∈ K, b (t,X (t,y)) ≠ 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ (M n) z)+soundSpaceOperator (M n z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => F₀ (z,θ))) →
    EqOn R rem (O ×ˢ univ) → EqOn R' (fun w => R w+profileLinearized Z B w) (O ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      materialDerivative v (fun x => κ (x,θ)) z =
        amplitudeRhs (velocityJacobian v z) (b z) (κ (z,θ))-phaseTransverse (b z) (R (z,θ)).fst) →
    ∀ t ∈ I, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      (R' (z,θ)).fst = phaseLongitudinal (b z) (read (z,θ)).fst +
        (2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (κ (z,θ))) ∧
      (R' (z,θ)).snd = (read (z,θ)).snd +
        (fderiv ℝ (fun x => c (t,x)) z.2 (κ (z,θ))-c z*spatialDivergence (fun x => κ (x,θ)) z) := by
  intro I S Ω O Z V V₀ F₀ rem B G read hv hc hb hX hR hR' hκ hFamily hFirst hNz hMean hRem hInc hRate
  have hnI : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hV₀n : V₀ n = U n := Function.update_self _ _ _
  have hV₀ (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (V₀ i) Ω := by
    by_cases he : i = n
    · subst i
      rw [hV₀n]
      exact (hFamily n hnI).2
    · rw [show V₀ i = V i from Function.update_of_ne he _ _]
      exact ((hFamily i hi).1.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)).add (hFamily i hi).2
  have hBase := closedPretransverse_acoustic_components_of_mean hT hp hn Z (M n) b V₀ R
    (hv.prodMk hc) (hFamily n hnI).1 hb hV₀ hR hFirst
    (fun z hz => by simpa only [hV₀n,F₀] using hMean z hz)
    (fun w hw => by simpa only [hV₀n,rem] using hRem hw)
  have hK := longitudinalRemainder_components_on_closedLabels hT v b X c κ R R' hv hc hκ
    hb.continuousOn hX hR hR' hNz hInc hRate
  intro t ht y hy θ z
  have h := hBase z ⟨ht,mem_univ _⟩ θ
  simp only [hV₀n] at h
  obtain ⟨h₁,h₂⟩ := hK t ht y hy θ
  exact ⟨h₁.trans (congrArg (·+_) h.1),h₂.trans (congrArg (·+_) h.2)⟩

end ChaplyginBlowup.Acoustic
