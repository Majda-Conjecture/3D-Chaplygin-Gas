import ChaplyginBlowup.SeedClosedPrimitiveSpatialGrades

/-! Time derivatives at either face of the slab have the same fixed
spatial support as the profile. Slicing removes the time variable and
leaves a smooth function of space and angle. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem closedProfile_word_slice_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {K : Set Space} (hK : IsClosed K)
    {U : SpaceTime × ℝ → E} (t : Icc (0:ℝ) T) (d : List (SpaceTime × ℝ)) :
    let I := Icc (0:ℝ) T
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let slice (y : Space × ℝ) := orderedDerivativeWithin Ω d U ((t,y.1),y.2)
    ContDiffOn ℝ ∞ U Ω → (∀ s ∈ I, ∀ x ∉ K, ∀ θ, U ((s,x),θ)=0) →
    ContDiff ℝ ∞ slice ∧ tsupport slice ⊆ K ×ˢ (univ : Set ℝ) := by
  intro I Ω slice smooth off
  have unique : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have embed : ContDiff ℝ ∞ (fun y : Space × ℝ => (((t:ℝ),y.1),y.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have sSlice : ContDiff ℝ ∞ slice := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn unique smooth d).comp embed.contDiffOn
      (fun y _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩))
  refine ⟨sSlice,closure_minimal ?_ (hK.prod isClosed_univ)⟩
  have vanishes (l : List (SpaceTime × ℝ)) :
      ∀ y ∈ Ω, y.1.2 ∉ K → orderedDerivativeWithin Ω l U y = 0 := by
    induction l with
    | nil => exact fun y hy ho => off y.1.1 hy.1.1 y.1.2 ho y.2
    | cons e l ih =>
      intro y hy ho
      have near : ∀ᶠ z in 𝓝[Ω] y, z.1.2 ∉ K := mem_nhdsWithin_of_mem_nhds
        ((continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds ho))
      have eq : orderedDerivativeWithin Ω l U =ᶠ[𝓝[Ω] y] fun _ => (0:E) := by
        filter_upwards [self_mem_nhdsWithin,near] with z hz hzo
        exact ih z hz hzo
      change fderivWithin ℝ _ Ω y e = 0
      rw [eq.fderivWithin_eq_of_mem hy,fderivWithin_const_apply]
      rfl
  intro y hy
  refine ⟨?_,mem_univ _⟩
  by_contra outside
  exact hy (vanishes d ((t,y.1),y.2) ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩ outside)

end ChaplyginBlowup.Seed
