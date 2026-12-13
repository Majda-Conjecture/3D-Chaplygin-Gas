import ChaplyginBlowup.SeedAngularMaterialJets

/-! Move an Eulerian time derivative inside the angular derivatives on
the original closed slab by applying the material identity with zero drift. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem angularJet_of_physical_timeDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {u : SpaceTime × ℝ → E} (j : ℕ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Ut := orderedDerivativeWithin Ω [(((1,0):SpaceTime),0)] u
    let l := List.replicate j ((0,1):SpaceTime × ℝ)
    ContDiffOn ℝ ∞ u Ω → ∀ z ∈ S, ∀ θ,
      fderivWithin ℝ (fun y => orderedDerivativeWithin Ω l u (y,θ)) S z (1,0) =
        iteratedDeriv j (fun β => Ut (z,β)) θ := by
  intro S Ω Ut l hu z hz θ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hUt : ContDiffOn ℝ ∞ Ut Ω := orderedDerivativeWithin_contDiffOn (hS.prod uniqueDiffOn_univ) hu _
  have slice (q : SpaceTime) (hq : q ∈ S) (β : ℝ) :
      fderivWithin ℝ (fun y => u (y,β)) S q (1,0) = Ut (q,β) := by
    have h := ((hu.differentiableOn (by simp) (q,β) ⟨hq,mem_univ β⟩).hasFDerivWithinAt.comp q
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q β).hasFDerivWithinAt
      (show MapsTo (fun y => (y,β)) S Ω from fun y hy => ⟨hy,mem_univ β⟩)).fderivWithin (hS q hq)
    exact congrArg (fun L : SpaceTime →L[ℝ] E => L (1,0)) h
  have law := angularJets_material_equation_closed hT (fun _ => 0) (fun _ => (0 : E →L[ℝ] E)) (k := u) (F := Ut)
    j hu hUt (fun q hq β => by simpa only [zero_apply,zero_add] using slice q hq β) z hz θ
  refine Eq.trans ?_ (closedProfile_angleJet_eq_iteratedDeriv hS hUt j hz θ)
  simpa only [zero_apply,zero_add] using law

end ChaplyginBlowup.Seed
