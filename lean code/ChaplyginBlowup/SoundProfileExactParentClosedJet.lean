import ChaplyginBlowup.SoundProfileResidualJets
import ChaplyginBlowup.SoundSpeed
import ChaplyginBlowup.ClosedSobolevJacobiCurvatureBound

/-! The actual old solution has zero closed-slab jet residual. This
uses its sound equations in the interior and continuity at both faces. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 10000000 in
theorem soundJetResidualWithin_eqOn_zero_of_soundEquations
    {T : ℝ} (hT : 0 < T) (v : SpaceTime → Space) (c : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) := (v z,c z)
    ContDiffOn ℝ ∞ W S → SoundEquations (fun t x => v (t,x)) (fun t x => c (t,x)) T →
    EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S := by
  intro I S W hW hEq
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hSub : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hOpen : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hReaches : S ⊆ closure O := by
    simp only [S,I,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have hDiff : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hJet := hW.fderivWithin hDiff (m := ∞) (by simp)
  have hCont : ContinuousOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) S :=
    ((hJet.clm_apply contDiffOn_const).add (soundSpace_contDiffOn hW hJet)).continuousOn
  refine EqOn.of_subset_closure ?_ hCont continuousOn_const hSub hReaches
  rintro ⟨t,x⟩ hz
  have ht : t ∈ Ico (0:ℝ) T := Ioo_subset_Ico_self hz.1
  have hNear := Filter.mem_of_superset (hOpen.mem_nhds hz) hSub
  have hDiffAt : DifferentiableAt ℝ W (t,x) := (hW.contDiffAt hNear).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ v (t,x) := hDiffAt.fst
  have hc : DifferentiableAt ℝ c (t,x) := hDiffAt.snd
  have hV : derivWithin (fun s => v (s,x)) (Ici 0) t = directional (1,0) v (t,x) :=
    (slice_derivative hv).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht.1)
  have hC : derivWithin (fun s => c (s,x)) (Ici 0) t = directional (1,0) c (t,x) :=
    (slice_derivative hc).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht.1)
  obtain ⟨hMass,hMomentum⟩ := hEq t ht x
  change soundJetResidual (W (t,x)) (fderivWithin ℝ W S (t,x)) = (0,0)
  rw [fderivWithin_of_mem_nhds hNear,soundJetResidual_eq_soundResidual hv hc]
  apply Prod.ext
  · change materialDerivative v v (t,x)-c (t,x) • spatialGradient c (t,x) = 0
    rw [materialDerivative_eq_time_add_spatial_of_differentiableAt hv,← hV,spatialGradient_slice hc]
    exact sub_eq_zero.mpr hMomentum
  · change materialDerivative v c (t,x)-c (t,x)*spatialDivergence v (t,x) = 0
    rw [materialDerivative_eq_time_add_spatial_of_differentiableAt hc,← hC]
    exact sub_eq_zero.mpr hMass

theorem soundJetResidualWithin_eqOn_zero_of_actual_parent {T Tparent : ℝ}
    (hT : 0 < T) (hParent : T ≤ Tparent) {u : Flow} (sol : SolvesOn u Tparent) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
    ContDiffOn ℝ ∞ W S → EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S := by
  intro S W hW
  have hSound := (solves_iff_sound_equations sol.positiveTime sol.smoothV sol.smoothRho sol.positiveRho).mp sol
  exact soundJetResidualWithin_eqOn_zero_of_soundEquations hT (fun z => u.v z.1 z.2)
    (fun z => (u.ρ z.1 z.2)⁻¹) hW (fun t ht x => hSound t ⟨ht.1,ht.2.trans_le hParent⟩ x)

end ChaplyginBlowup.Acoustic
