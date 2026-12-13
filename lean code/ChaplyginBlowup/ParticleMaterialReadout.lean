import ChaplyginBlowup.CylindricalJets
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A derivative along the actual particle path is the within-slab
material derivative of its Eulerian readout, including both endpoints. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderivWithin_material_of_particle_readout {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {A F : SpaceTime → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ 1 A S →
    (∀ t ∈ I, Function.Surjective (fun a => X (t,a))) →
    (∀ t ∈ I, ∀ a, HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) I t) →
    (∀ t ∈ I, ∀ a, HasDerivWithinAt (fun s => A (s,X (s,a))) (F (t,X (t,a))) I t) →
    ∀ z ∈ S, fderivWithin ℝ A S z (1,v z) = F z := by
  intro I S hA hOnto hX hFA z hz
  obtain ⟨a,ha⟩ := hOnto z.1 hz.1 z.2
  have hTI : UniqueDiffWithinAt ℝ I z.1 := uniqueDiffOn_Icc hT z.1 hz.1
  let Z (s : ℝ) : SpaceTime := (s,X (s,a))
  have hZ : HasDerivWithinAt Z (1,v (z.1,X (z.1,a))) I z.1 :=
    (hasDerivWithinAt_id z.1 I).prodMk (hX z.1 hz.1 a)
  have hMaps : MapsTo Z I S := fun s hs => ⟨hs,mem_univ _⟩
  have he : Z z.1 = z := Prod.ext rfl ha
  have hDA : HasFDerivWithinAt A (fderivWithin ℝ A S (Z z.1)) S (Z z.1) := by
    rw [he]
    exact (hA.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have h := (hDA.comp_hasDerivWithinAt z.1 hZ hMaps).derivWithin hTI
  change derivWithin (fun s => A (s,X (s,a))) I z.1 = _ at h
  rw [(hFA z.1 hz.1 a).derivWithin hTI] at h
  change F (Z z.1) = fderivWithin ℝ A S (Z z.1) (1,v (Z z.1)) at h
  rw [he] at h
  exact h.symm

end ChaplyginBlowup
