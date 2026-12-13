import ChaplyginBlowup.SeedMeanPhysicalCone
import ChaplyginBlowup.SoundPreparedTraceZeroResidual

/-! The coordinate derivatives in the finite propagation estimate are
bounded by the same three first-order physical trace representatives. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology BoundedContinuousFunction

namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 6500000 in
theorem preparedTrace_spatialConeCoefficient {T : ℝ} {W : SpaceTime → SoundState}
    (Z : List (Fin 3) → Trace T Cᵇ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ W S →
    (∀ (t : I) x, soundFibreEquiv (W (t,x)) = soundRest+Z [] t x) →
    (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
    ∀ z ∈ O, ∀ i : Fin 3, ‖fderiv ℝ (soundFibreEquiv ∘ W) z (0,axis i)‖ ≤
      ∑ j : Fin 3, ‖Z [j]‖ := by
  intro I S O hW hRep hSpace z hz i
  let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
  have hn : S ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hD := ((soundFibreEquiv.contDiff.comp_contDiffOn hW).contDiffAt hn).differentiableAt (by simp)
  let e := ContinuousLinearMap.inr ℝ ℝ Space
  have hin : HasFDerivAt (fun x : Space => (z.1,x)) e z.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id _)
  have hSlice : (fun x => soundFibreEquiv (W (z.1,x))) = (fun x => soundRest+Z [] t x) :=
    funext (hRep t)
  have hComp := (hD.hasFDerivAt.comp z.2 hin).fderiv
  change fderiv ℝ (fun y => soundFibreEquiv (W (z.1,y))) z.2 =
    (fderiv ℝ (soundFibreEquiv ∘ W) z).comp e at hComp
  rw [hSlice,((hSpace [] t z.2).const_add soundRest).fderiv] at hComp
  have hValue := congrArg (fun J : Space →L[ℝ] AcousticFibre => J (axis i)) hComp
  change soundSpatialDifferential (fun j => Z [j] t z.2) (axis i) =
    fderiv ℝ (soundFibreEquiv ∘ W) z (0,axis i) at hValue
  rw [← hValue,soundSpatialDifferential_axis]
  exact ((Z [i] t).norm_coe_le_norm z.2).trans (((Z [i]).norm_coe_le_norm t).trans
    (Finset.single_le_sum (f := fun j : Fin 3 => ‖Z [j]‖) (fun j _ => norm_nonneg (Z [j])) (Finset.mem_univ i)))

end ChaplyginBlowup.Seed
