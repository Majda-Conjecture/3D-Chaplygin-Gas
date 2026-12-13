import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.Ray

/-! Extend the actual leading-amplitude equation to the two faces of
the closed physical time window and pull it back along the chosen flow. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 10000000 in
/-- The actual first wave `f(θ) a(t,X(t,y))` follows the same homogeneous
amplitude equation at each closed time and label. -/
theorem leadingProfile_hasDerivWithinAt_of_amplitudeEquation {T : ℝ} (hT : 0 < T)
    (X v b a : SpaceTime → Space) (f : ℝ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S →
    (∀ z ∈ S, b z ≠ 0) →
    (∀ z ∈ O, materialDerivative v a z = amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    ∀ (t : I) y θ, let z : SpaceTime := (t,X (t,y))
      HasDerivWithinAt (fun s => f θ • a (s,X (s,y)))
        (amplitudeRhs (velocityJacobian v z) (b z) (f θ • a z)) I (t:ℝ) := by
  intro I S O hFlow hv hb ha hBnz hAmp
  let F (z : SpaceTime) := fderivWithin ℝ a S z (1,v z)
  let M := velocityJacobian v
  let G (z : SpaceTime) := amplitudeRhs (M z) (b z) (a z)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hF : ContinuousOn F S := ((ha.fderivWithin hS (m := ∞) (by simp)).clm_apply
    (contDiffOn_const.prodMk hv)).continuousOn
  have hM : ContDiffOn ℝ ∞ M S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hv 0).1
  have hMa : ContinuousOn (fun z => M z (a z)) S := hM.continuousOn.clm_apply ha.continuousOn
  have hNorm : ContinuousOn (fun z => ‖b z‖^2) S := hb.continuousOn.norm.pow 2
  have hInner : ContinuousOn (fun z => (2:ℝ)*⟪b z,M z (a z)⟫_ℝ) S :=
    continuousOn_const.mul (hb.continuousOn.inner hMa)
  have hG : ContinuousOn G S := hMa.neg.add
    ((hInner.div hNorm (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (hBnz z hz)))).smul hb.continuousOn)
  have hInterior : EqOn F G O := by
    intro z hz
    change fderivWithin ℝ a S z (1,v z) = G z
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hz) hOS)]
    exact hAmp z hz
  have hEq : EqOn F G S := by
    refine EqOn.of_subset_closure hInterior hF hG hOS ?_
    simp only [S,I,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  intro t y θ z
  have hz : z ∈ S := ⟨t.property,mem_univ _⟩
  have hPath : HasDerivWithinAt (fun s => (s,X (s,y))) (1,v z) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hFlow.path_rate t y)
  have hD := (ha.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hMap : MapsTo (fun s => (s,X (s,y))) I S := fun _ hs => ⟨hs,mem_univ _⟩
  have h := hD.comp_hasDerivWithinAt (t:ℝ) hPath hMap
  change HasDerivWithinAt (fun s => a (s,X (s,y))) (F z) I (t:ℝ) at h
  rw [hEq hz] at h
  apply (h.const_smul (f θ)).congr_deriv
  simp only [G,M,amplitudeRhs,map_smul,real_inner_smul_right,smul_add,smul_neg,smul_smul]
  congr 1
  ring

end ChaplyginBlowup.Acoustic
