import ChaplyginBlowup.SoundClassicalJets
import ChaplyginBlowup.SoundSpeed

/-! The sound perturbation of each original Euler solution satisfies
the exact quadratic equation used in the spatial-jet limit. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Newtonian

def flowSoundField (u : Flow) : SpaceTime → AcousticFibre :=
  soundPerturbation (Function.uncurry u.v) (fun z => (u.ρ z.1 z.2)⁻¹)

theorem flowSoundField_snd (u : Flow) (z : SpaceTime) : (flowSoundField u z).snd = u.v z.1 z.2 := rfl

theorem flowSoundField_fst (u : Flow) (z : SpaceTime) :
    1+(flowSoundField u z).fst = (u.ρ z.1 z.2)⁻¹ := by
  change 1+((u.ρ z.1 z.2)⁻¹-1) = _
  ring

theorem flowSoundField_contDiffOn {u : Flow} {T : ℝ} (hu : SolvesOn u T) :
    ContDiffOn ℝ ∞ (flowSoundField u) (Ico 0 T ×ˢ (univ : Set Space)) := by
  have hc : ContDiffOn ℝ ∞ (fun z : SpaceTime => (u.ρ z.1 z.2)⁻¹)
      (Ico 0 T ×ˢ (univ : Set Space)) :=
    hu.smoothRho.inv fun z hz => (hu.positiveRho z.1 hz.1 z.2).ne'
  exact energyPairMap.contDiff.comp_contDiffOn ((hc.sub contDiffOn_const).prodMk hu.smoothV)

private theorem materialDerivative_timeSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : SpaceTime → Space} {f : SpaceTime → E} {z : SpaceTime}
    (hf : DifferentiableAt ℝ f z) (hz : 0 ≤ z.1) :
    materialDerivative v f z = derivWithin (fun t => f (t,z.2)) (Ici 0) z.1+
      (fderiv ℝ (fun x => f (z.1,x)) z.2) (v z) := by
  have hT : derivWithin (fun t => f (t,z.2)) (Ici 0) z.1 = fderiv ℝ f z (1,0) :=
    (slice_derivative hf).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hz)
  have hx : HasFDerivAt (fun x : Space => f (z.1,x))
      ((fderiv ℝ f z).comp (inr ℝ ℝ Space)) z.2 :=
    (show HasFDerivAt f (fderiv ℝ f z) (z.1,z.2) from hf.hasFDerivAt).comp z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  rw [hT,hx.fderiv]
  change fderiv ℝ f z (1,v z) = fderiv ℝ f z (1,0)+fderiv ℝ f z (0,v z)
  rw [← map_add]
  simp

set_option maxHeartbeats 8500000 in
theorem flowSoundField_equation {u : Flow} {T : ℝ} (hu : SolvesOn u T) :
    EqOn (directional (1,0) (flowSoundField u))
      (fun z => ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+flowSoundField u z)
        (directional (soundSpatialAxis i) (flowSoundField u) z))
      (Ioo 0 T ×ˢ (univ : Set Space)) := by
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let V := Function.uncurry u.v
  let C (z : SpaceTime) := (u.ρ z.1 z.2)⁻¹
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hSub : O ⊆ Ico 0 T ×ˢ (univ : Set Space) := prod_mono Ioo_subset_Ico_self Subset.rfl
  have hv : ContDiffOn ℝ ∞ V O := hu.smoothV.mono hSub
  have hc : ContDiffOn ℝ ∞ C O := (hu.smoothRho.mono hSub).inv
    fun z hz => (hu.positiveRho z.1 (hSub hz).1 z.2).ne'
  have hE := (solves_iff_sound_equations hu.positiveTime hu.smoothV hu.smoothRho hu.positiveRho).mp hu
  intro z hz
  have hn : O ∈ 𝓝 z := hO.mem_nhds hz
  have hvz := (hv.contDiffAt hn).differentiableAt (by simp)
  have hcz := (hc.contDiffAt hn).differentiableAt (by simp)
  have ht := (hSub hz).1
  have hG : gradient (fun x => C (z.1,x)) z.2 = spatialGradient C z :=
    (spatialGradient_slice hcz).symm
  have hR : soundResidual V C z = 0 := by
    have h := hE z.1 ht z.2
    apply Prod.ext
    · change materialDerivative V V z-C z • spatialGradient C z = 0
      rw [materialDerivative_timeSlice hvz ht.1,← hG]
      exact sub_eq_zero.mpr h.2
    · change materialDerivative V C z-C z*spatialDivergence V z = 0
      rw [materialDerivative_timeSlice hcz ht.1,spatialDivergence]
      exact sub_eq_zero.mpr h.1
  have h := soundPerturbation_symmetric_equation hvz hcz
  rw [hR] at h
  have hZero : energyPairMap (0,0) = 0 := map_zero _
  exact sub_eq_zero.mp (h.trans hZero)

end ChaplyginBlowup.Acoustic
