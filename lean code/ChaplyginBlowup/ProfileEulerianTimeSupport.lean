import ChaplyginBlowup.ProfileEulerianTimePullback

/-! Every actual Eulerian time jet keeps the same pulled-back closed
support. The assertion includes the one-sided time jets at both faces. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Ray

open Acoustic (SpaceTime)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 11000000 in
theorem profile_eulerianTimeJet_zero_off_label_support {T : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space)
    (u : ℝ × (Space × ℝ) → E) {K : Set (Space × ℝ)} (hK : IsClosed K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set (Space × ℝ))
    ContDiffOn ℝ ∞ u S →
    ContDiffOn ℝ ∞ X (I ×ˢ (univ : Set Space)) → ContDiffOn ℝ ∞ Y (I ×ˢ (univ : Set Space)) →
    (∀ (t : I) y, HasDerivWithinAt (fun r => X (r,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ (t : I) z, z ∉ K → u (t,z) = 0) →
    let U (z : ℝ × (Space × ℝ)) := u (z.1,(Y (z.1,z.2.1),z.2.2))
    ∀ j (t : I) x θ, (Y (t,x),θ) ∉ K → iteratedDerivWithin j (fun r => U (r,(x,θ))) I t = 0 := by
  intro I S hu hX hY hPath hYX hXY hZero U
  let L (j : ℕ) (z : ℝ × (Space × ℝ)) :=
    iteratedDerivWithin j (fun r => U (r,(X (z.1,z.2.1),z.2.2))) I z.1
  obtain ⟨h₀,_,hRec⟩ := profile_eulerianTimeJet_pullback_recurrence hT X Y v u hu hX hY hPath hYX hXY
  have hL (j : ℕ) : ∀ (t : I) (z : Space × ℝ), z ∉ K → L j (t,z) = 0 := by
    induction j with
    | zero => exact fun t z hz => (h₀ ⟨t.property,mem_univ z⟩).trans (hZero t z hz)
    | succ j ih =>
      intro t z hz
      have hTimeEq : EqOn (fun r => L j (r,z)) (fun _ => (0:E)) I := fun r hr => ih ⟨r,hr⟩ z hz
      have hTime : derivWithin (fun r => L j (r,z)) I t = 0 := by
        rw [derivWithin_congr hTimeEq (hTimeEq t.property)]
        exact (hasDerivWithinAt_const (t:ℝ) I (0:E)).derivWithin (uniqueDiffOn_Icc hT t t.property)
      have hn : ∀ᶠ p in 𝓝 z, p ∉ K := hK.isOpen_compl.mem_nhds hz
      have hSpaceEq : (fun p => L j (t,p)) =ᶠ[𝓝 z] fun _ => (0:E) := hn.mono fun p hp => ih t p hp
      have hSpace : fderiv ℝ (fun p => L j (t,p)) z = 0 := by
        rw [hSpaceEq.fderiv_eq]
        exact (hasFDerivAt_const (𝕜 := ℝ) (0:E) z).fderiv
      rcases z with ⟨y,θ⟩
      change L (j+1) (t,(y,θ)) = 0
      have hR := hRec j t y θ
      change L (j+1) (t,(y,θ)) = derivWithin (fun r => L j (r,(y,θ))) I t -
        fderiv ℝ (fun p => L j (t,p)) (y,θ)
          ((fderiv ℝ (fun x => Y (t,x)) (X (t,y))) (v (t,X (t,y))),0) at hR
      rw [hR,hTime,hSpace]
      simp
  intro j t x θ hx
  have h := hL j t (Y (t,x),θ) hx
  change iteratedDerivWithin j (fun r => U (r,(X (t,Y (t,x)),θ))) I t = 0 at h
  rwa [hXY t x] at h

end ChaplyginBlowup.Ray
