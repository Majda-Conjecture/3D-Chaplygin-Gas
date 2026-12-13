import ChaplyginBlowup.SoundEulerRepresentation
import ChaplyginBlowup.CylindricalJets

/-! On the actual exact seed, the pointwise equations extend to the
two time faces as the derivatives within the original closed interval. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 4600000 in
theorem flowSoundField_equation_on_closed_slab {T : ℝ} {u : Flow}
    (solution : SolvesOn u T)
    (smooth : ContDiffOn ℝ ∞ (flowSoundField u) (Icc 0 T ×ˢ (univ : Set Space))) :
    ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt
      (fun q => flowSoundField u (q,x))
      (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+flowSoundField u (t,x))
        (directional (axis i) (fun y => flowSoundField u (t,y)) x))
      (Icc 0 T) (t:ℝ) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let Z := flowSoundField u
  let D := fderivWithin ℝ Z S
  let flux (z : SpaceTime) :=
    ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+Z z) (D z (0,axis i))
  have hT := solution.positiveTime
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sD : ContinuousOn D S :=
    (smooth.fderivWithin hS (m := ∞) (by simp)).continuousOn
  have cFlux : ContinuousOn flux S := by
    apply continuousOn_finsetSum Finset.univ
    intro i _
    exact (((soundPrincipal (axis i)).continuous.comp_continuousOn
      (continuousOn_const.add smooth.continuousOn))).clm_apply (sD.clm_apply continuousOn_const)
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have close : S ⊆ closure O := by
    simp only [S,I,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have original := flowSoundField_equation solution
  have equation : EqOn (fun z => D z (1,0)) flux S := by
    apply EqOn.of_subset_closure (s := O) (t := S) _
      (sD.clm_apply continuousOn_const) cFlux hOS close
    intro z hz
    have neighborhood : S ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) hOS
    dsimp only [D,flux]
    rw [fderivWithin_of_mem_nhds neighborhood]
    exact original hz
  intro t x
  let z : SpaceTime := (t,x)
  have hz : z ∈ S := ⟨t.property,mem_univ x⟩
  have dz : HasFDerivWithinAt Z (D z) S z :=
    (smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have time : HasDerivWithinAt (fun q : ℝ => (q,x)) (1,0) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
  have maps : MapsTo (fun q : ℝ => (q,x)) I S := fun _ hq => ⟨hq,mem_univ x⟩
  have read := dz.comp_hasDerivWithinAt (t:ℝ) time maps
  rw [show D z (1,0) = flux z from equation hz] at read
  have hSpace (i : Fin 3) : directional (axis i) (fun y => Z (t,y)) x = D z (0,axis i) := by
    have p := congrArg (fun A : Space →L[ℝ] AcousticFibre => A (axis i))
      (fderiv_spaceSlice (smooth.differentiableOn (by simp)) t.property x)
    exact p
  apply read.congr_deriv
  exact Finset.sum_congr rfl (fun i _ =>
    congrArg (soundPrincipal (axis i) (soundRest+Z z)) (hSpace i).symm)

end ChaplyginBlowup.Acoustic
