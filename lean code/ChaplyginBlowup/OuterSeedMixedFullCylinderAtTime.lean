import ChaplyginBlowup.SeedInitialMixedDerivativeTensor
import ChaplyginBlowup.SeedSeparatedProfileMixedNorms

/-! Read the full space-angle tensor of any physical time jet on the
original closed cylinder from its actual mixed-coordinate estimates. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev

set_option maxHeartbeats 5000000 in
theorem full_cylinder_time_jet_of_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T B : ℝ} (ht : 0 < T) (F : SpaceTime × ℝ → E) (i n : ℕ) (t : Icc (0:ℝ) T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := orderedDerivativeWithin Ω (List.replicate i (((1,0):SpaceTime),(0:ℝ))) F
    let slice (y : Space × ℝ) := D ((t,y.1),y.2)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) Angle.period))
    ContDiffOn ℝ ∞ F Ω →
    (∀ (l : List (Fin 3)) (j : ℕ), l.length+j = n → ProfileMixedBounds (profileMixedJet T F t i j l) B) →
    MemLp (iteratedFDeriv ℝ n slice) 2 ν ∧
    eLpNorm (iteratedFDeriv ℝ n slice) 2 ν ≤ ENNReal.ofReal ((4:ℝ)^n*(Real.sqrt Angle.period*B)) := by
  intro S Ω D slice ν sF mixed
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have sD : ContDiffOn ℝ ∞ D Ω := orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) sF _
  have embed : ContDiff ℝ ∞ (fun y : Space × ℝ => (((t:ℝ),y.1),y.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have smooth : ContDiff ℝ ∞ slice := contDiffOn_univ.mp
    (sD.comp embed.contDiffOn (fun y _ => ⟨⟨t.property,mem_univ y.1⟩,mem_univ y.2⟩))
  have words (l : List (Fin 3)) (j : ℕ) (hlen : l.length+j = n) :
      let G (z : Space × ℝ) := coordinateJet (fun x => iteratedDeriv j (fun θ => slice (x,θ)) z.2) l z.1
      MemLp G 2 ν ∧ lpNorm G 2 ν ≤ Real.sqrt Angle.period*B := by
    intro G
    have equiv : G = profileMixedJet T F t i j l := by
      funext y
      have eq : (fun x => iteratedDeriv j (fun θ => slice (x,θ)) y.2) =
          fun x : Space => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) D ((t,x),y.2) := by
        exact funext fun x => (closedProfile_angleJet_eq_iteratedDeriv hs sD j
          (z := (t,x)) ⟨t.property,mem_univ x⟩ y.2).symm
      exact congrArg (fun f : Space → E => coordinateJet f l y.1) eq
    rw [equiv]
    exact (mixed l j hlen).2.2
  obtain ⟨mem,rate⟩ := initial_fullJet_of_mixed_coordinates smooth ν n words
  exact ⟨mem,(ofReal_lpNorm mem).symm.le.trans (ENNReal.ofReal_le_ofReal rate)⟩

end ChaplyginBlowup.Seed
