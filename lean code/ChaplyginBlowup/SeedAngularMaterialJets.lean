import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.WeightedSlabJetNorm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Angular derivatives of the same forced transverse equation.
The particle velocity and the ray matrix are independent of angle.
The derivative identities include the two time faces. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed
open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closedProfile_angleJet_eq_iteratedDeriv {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    {U : SpaceTime × ℝ → E} (hU : ContDiffOn ℝ ∞ U (S ×ˢ (univ : Set ℝ)))
    (j : ℕ) {z : SpaceTime} (hz : z ∈ S) (θ : ℝ) :
    orderedDerivativeWithin (S ×ˢ (univ : Set ℝ))
      (List.replicate j ((0,1):SpaceTime × ℝ)) U (z,θ) =
      iteratedDeriv j (fun s => U (z,s)) θ := by
  let Ω := S ×ˢ (univ : Set ℝ)
  induction j generalizing θ with
  | zero => rfl
  | succ j ih =>
    let H := orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) U
    have hH := (orderedDerivativeWithin_contDiffOn (hS.prod uniqueDiffOn_univ) hU
      (List.replicate j ((0,1):SpaceTime × ℝ))).differentiableOn (by simp)
    have hd := ((hH (z,θ) ⟨hz,mem_univ θ⟩).hasFDerivWithinAt.comp_hasFDerivAt θ
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z θ)
      (Eventually.of_forall fun s => ⟨hz,mem_univ s⟩)).hasDerivAt.deriv
    rw [List.replicate_succ,iteratedDeriv_succ,← funext ih]
    exact hd.symm

private theorem slowSlice_within {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    {U : SpaceTime × ℝ → E} (hu : DifferentiableOn ℝ U (S ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ S) (θ : ℝ) (d : SpaceTime) :
    fderivWithin ℝ (fun w => U (w,θ)) S z d = fderivWithin ℝ U (S ×ˢ univ) (z,θ) (d,0) := by
  have h := (hu (z,θ) ⟨hz,mem_univ θ⟩).hasFDerivWithinAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z θ).hasFDerivWithinAt
    (show MapsTo (fun w => (w,θ)) S (S ×ˢ univ) from fun w hw => ⟨hw,mem_univ θ⟩)
  exact congrArg (fun A : SpaceTime →L[ℝ] E => A d) (h.fderivWithin (hS z hz))

set_option maxHeartbeats 8000000 in
theorem angularJets_material_equation_closed {T : ℝ} (hT : 0 < T)
    (v : SpaceTime → Space) (B : SpaceTime → E →L[ℝ] E)
    {k F : SpaceTime × ℝ → E} (j : ℕ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let l := List.replicate j ((0,1):SpaceTime × ℝ)
    let K := orderedDerivativeWithin Ω l k
    let G := orderedDerivativeWithin Ω l F
    ContDiffOn ℝ ∞ k Ω → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, ∀ θ, fderivWithin ℝ (fun w => k (w,θ)) S z (1,v z) =
      B z (k (z,θ))+F (z,θ)) →
    ∀ z ∈ S, ∀ θ, fderivWithin ℝ (fun w => K (w,θ)) S z (1,v z) = B z (K (z,θ))+G (z,θ) := by
  intro S Ω l K G hk hF hLaw z hz θ
  let O := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ
  have hOS : O ⊆ Ω := prod_mono (prod_mono Ioo_subset_Icc_self Subset.rfl) Subset.rfl
  have hCl : Ω ⊆ closure O := by
    simp only [O,Ω,S,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  let e : SpaceTime × ℝ := ((1,v z),0)
  let H := orderedDerivativeWithin Ω [e] k
  have hH := orderedDerivativeWithin_contDiffOn hΩ hk [e]
  have hK := orderedDerivativeWithin_contDiffOn hΩ hk l
  have hc : EqOn (orderedDerivativeWithin Ω l H) (orderedDerivativeWithin Ω (e::l) k) Ω := by
    apply EqOn.of_subset_closure _ (orderedDerivativeWithin_contDiffOn hΩ hH l).continuousOn
      (orderedDerivativeWithin_contDiffOn hΩ hk (e::l)).continuousOn hOS hCl
    intro w hw
    have hOne : EqOn H (directional e k) O := orderedDerivativeWithin_eqOn_open hO hOS [e] k
    rw [orderedDerivativeWithin_eqOn_open hO hOS l H hw,orderedDerivative_congr hO l hOne hw,
      orderedDerivative_directional hO l e (hk.mono hOS) hw]
    exact (orderedDerivativeWithin_eqOn_open hO hOS (e::l) k hw).symm
  let V := (B z) ∘ k + F
  have hBk := (B z).contDiff.comp_contDiffOn hk
  have hV : ContDiffOn ℝ ∞ V Ω := hBk.add hF
  have hSlice : (fun s => H (z,s)) = fun s => V (z,s) := by
    funext s
    exact (slowSlice_within hS (hk.differentiableOn (by simp)) hz s (1,v z)).symm.trans
      (hLaw z hz s)
  have hw : (z,θ) ∈ Ω := ⟨hz,mem_univ θ⟩
  rw [slowSlice_within hS (hK.differentiableOn (by simp)) hz]
  change orderedDerivativeWithin Ω (e::l) k (z,θ) = _
  rw [← hc hw,closedProfile_angleJet_eq_iteratedDeriv hS hH j hz θ,hSlice,← closedProfile_angleJet_eq_iteratedDeriv hS hV j hz θ]
  exact (orderedDerivativeWithin_add_eq hΩ hBk hF l hw).trans
    (congrArg (fun a => a+G (z,θ)) (orderedDerivativeWithin_map hΩ hk (B z) l hw))

end ChaplyginBlowup.Seed
