import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.ProfileTotalJetProduct

/-! Recover the time coefficient of the actual transported phase on the
closed physical window, with the same total orders as the two inputs. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray

/-- The material phase equation gives the Eulerian time coefficient
on the closed slab, including both time faces. -/
theorem closed_material_phase_time_coefficient
    {T a r : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hr : 0 ≤ r) {N : ℕ}
    {φ : SpaceTime → ℝ} {m v : SpaceTime → Space} {H K : ℕ → ℝ}
    (hH : ∀ j, 0 ≤ H j) (hK : ∀ j, 0 ≤ K j) :
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let ψ (z : SpaceTime) := -⟪m z,v z⟫_ℝ
    ContDiffOn ℝ ∞ φ slab → ContDiffOn ℝ ∞ m slab → ContDiffOn ℝ ∞ v slab →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) (innerSL ℝ (m (t,x))) x) →
    EqOn (fun z => fderivWithin ℝ φ slab z (1,v z)) 0 slab →
    ProfileTotalJetBound T m N 0 a r H → ProfileTotalJetBound T v N 0 a r K →
    ContDiffOn ℝ ∞ ψ slab ∧ EqOn (fun z => fderivWithin ℝ φ slab z (1,0)) ψ slab ∧
      ProfileTotalJetBound T ψ N 0 a r (fun k => ∑ j ∈ Finset.range (k+1), 3*(H j*K (k-j))) := by
  intro I slab ψ hφ hm hv gradient material normalJets velocityJets
  refine ⟨(hm.inner (𝕜 := ℝ) hv).neg,?_,?_⟩
  · intro z hz
    have spatial : fderivWithin ℝ φ slab z (0,v z) = ⟪m z,v z⟫_ℝ := calc
      _ = fderiv ℝ (fun x => φ (z.1,x)) z.2 (v z) :=
        (congrArg (fun A : Space →L[ℝ] ℝ => A (v z))
          (fderiv_spaceSlice (hφ.differentiableOn (by simp)) hz.1 z.2)).symm
      _ = _ := by rw [(gradient ⟨z.1,hz.1⟩ z.2).fderiv]; rfl
    have zero : fderivWithin ℝ φ slab z (1,0)+⟪m z,v z⟫_ℝ = 0 := by
      have h : fderivWithin ℝ φ slab z (1,v z) = 0 := material hz
      rwa [show ((1:ℝ),v z) = (1,0)+(0,v z) by simp,map_add,spatial] at h
    exact add_eq_zero_iff_eq_neg.mp zero
  · let B := -((innerSL ℝ) : Space →L[ℝ] Space →L[ℝ] ℝ)
    have bound : ‖B‖ ≤ 1 := by
      apply opNorm_le_bound _ zero_le_one
      intro x
      apply opNorm_le_bound _ (by positivity)
      intro y
      simpa only [B,neg_apply,innerSL_apply_apply,norm_neg,one_mul]
        using norm_inner_le_norm x y
    exact normalJets.bilinear hT B bound ha hr hH hK hm hv velocityJets

end ChaplyginBlowup.Acoustic
