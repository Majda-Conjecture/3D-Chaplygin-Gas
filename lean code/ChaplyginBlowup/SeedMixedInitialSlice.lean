import ChaplyginBlowup.SeedSeparatedProfileMixedNorms

/-! Spatial and angular derivatives of a time slice only use that slice.
In particular, the third profile and its incoming part have the same
initial spatial and angular jets even when later steps change the profile. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem profileMixedJet_of_equal_time_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) {U V : SpaceTime × ℝ → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ V Ω → (∀ x θ, U ((t,x),θ) = V ((t,x),θ)) →
    ∀ j (l : List (Fin 3)), profileMixedJet T U t 0 j l = profileMixedJet T V t 0 j l := by
  intro S Ω su sv same j l
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  funext y
  have slice : (fun x : Space => orderedDerivativeWithin Ω α U ((t,x),y.2)) =
      fun x : Space => orderedDerivativeWithin Ω α V ((t,x),y.2) := by
    funext x
    have hz : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    exact (closedProfile_angleJet_eq_iteratedDeriv hs su j hz y.2).trans
      ((congrArg (fun f : ℝ → E => iteratedDeriv j f y.2) (funext (same x))).trans
        (closedProfile_angleJet_eq_iteratedDeriv hs sv j hz y.2).symm)
  exact congrArg (fun f : Space → E => orderedDerivative (l.map axis) f y.1) slice

end ChaplyginBlowup.Seed
