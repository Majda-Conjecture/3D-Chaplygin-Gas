import ChaplyginBlowup.ProfilePhysicalFrameTimeWeights

/-! The physical mixed estimate for the supported frame product is an
estimate of the same transverse profile returned by the closed solve. -/

noncomputable section

open Set Function
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9800000 in
theorem closedTransverse_timeSlices_eq_supportedFrameProduct {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {O K : Set Space} (hKO : K ⊆ O)
    (X Y : SpaceTime → Space) (κ : SpaceTime × ℝ → Space)
    (Q : ℝ × (Space × ℝ) → E →L[ℝ] Space) (W : ℝ × (Space × ℝ) → E) :
    let I := Icc (0:ℝ) T
    let D := O ×ˢ (univ : Set ℝ)
    let F := ((univ : Set ℝ) ×ˢ D).indicator (fun z : ℝ × (Space × ℝ) => Q z (W z))
    let u (z : ℝ × (Space × ℝ)) := F (z.1,(Y (z.1,z.2.1),z.2.2))
    (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ y ∈ O, ∀ (t : I) θ, κ ((t,X (t,y)),θ) = Q (t,(y,θ)) (W (t,(y,θ)))) →
    (∀ (t : I) y, y ∉ K → ∀ θ, κ ((t,X (t,y)),θ) = 0) →
    ∀ j (t : I), (fun x : Space × ℝ => iteratedDerivWithin j (fun s => κ ((s,x.1),x.2)) I t) =
      fun x : Space × ℝ => iteratedDerivWithin j (fun s => u (s,x)) I t := by
  intro I D F u hXY hFrame hOff j t
  funext x
  apply iteratedDerivWithin_congr _ t.property
  intro s hs
  let r : I := ⟨s,hs⟩
  let y := Y (s,x.1)
  have hX : X (s,y) = x.1 := hXY r x.1
  by_cases hy : y ∈ O
  · have hD : (s,(y,x.2)) ∈ (univ : Set ℝ) ×ˢ D := ⟨mem_univ _,hy,mem_univ _⟩
    have h := hFrame y hy r x.2
    change κ ((s,X (s,y)),x.2) = Q (s,(y,x.2)) (W (s,(y,x.2))) at h
    rw [hX] at h
    change κ ((s,x.1),x.2) = F (s,(y,x.2))
    simpa only [F,indicator_of_mem hD] using h
  · have hD : (s,(y,x.2)) ∉ (univ : Set ℝ) ×ˢ D := fun h => hy h.2.1
    have h := hOff r y (fun hyK => hy (hKO hyK)) x.2
    change κ ((s,X (s,y)),x.2) = 0 at h
    rw [hX] at h
    change κ ((s,x.1),x.2) = F (s,(y,x.2))
    simpa only [F,indicator_of_notMem hD] using h

end ChaplyginBlowup.Acoustic
