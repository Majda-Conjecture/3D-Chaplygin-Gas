import ChaplyginBlowup.ExactSoundParentThirdTimeClass
import ChaplyginBlowup.SeedFlowWeightedClassAtNewRadius

/-! The next packet uses a shorter time interval and its own weight
radius. Use the same exact state on both intervals. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

theorem exists_exact_parent_time_budget_on_packet :
    ∃ C : ℝ, 0 < C ∧ ∀ {T U a R Rold B : ℝ} {f : Flow},
    0 < T → T ≤ U → 0 ≤ a → 0 ≤ B → 1 ≤ R → 1 ≤ Rold →
    SolvesOn f U → WeightedSeedStateClass f U a Rold B →
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) := (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹)
    ContDiffOn ℝ ∞ W (Icc 0 U ×ˢ (univ : Set Space)) →
    SolvesOn f T ∧ ContDiffOn ℝ ∞ W S ∧
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C*(1+B)+a*Real.log Rold ∧
      ∀ (t : I) j, j ≤ 3 → WeightedSpatialJets a R A r H
        (fun x => iteratedDerivWithin j (fun s => flowSoundField f (s,x)) I (t:ℝ)) := by
  obtain ⟨C,hC,grade⟩ := WeightedSeedStateClass.exists_physical_time_jets_through_three
  refine ⟨C,hC,?_⟩
  intro T U a R Rold B f hT hTU ha hB hR hOld solution state I S W smooth
  have interval : Ico (0:ℝ) T ⊆ Ico 0 U := fun _ h => ⟨h.1,h.2.trans_le hTU⟩
  have sol : SolvesOn f T :=
    ⟨hT,solution.smoothV.mono (prod_mono interval Subset.rfl),
      solution.smoothRho.mono (prod_mono interval Subset.rfl),
      fun r hr x => solution.positiveRho r (interval hr) x,
      fun r hr x => solution.mass r (interval hr) x,
      fun r hr x => solution.momentum r (interval hr) x⟩
  have sW : ContDiffOn ℝ ∞ W S := smooth.mono (prod_mono (Icc_subset_Icc_right hTU) Subset.rfl)
  have shortened : WeightedSeedStateClass f T a Rold B := by
    obtain ⟨ζ,H,r,A,hζ,rep,hTime,hH,hr,hA,cost,data⟩ := state
    let lift (t : I) : Icc (0:ℝ) U := ⟨t,Icc_subset_Icc_right hTU t.property⟩
    exact ⟨ζ,H,r,A,hζ,fun t x => rep (lift t) x,hTime,hH,hr,hA,cost,fun i m t => data i m (lift t)⟩
  obtain ⟨H,r,A,hH,hr,hA,cost,jets⟩ := grade ha hB sol shortened sW
  let k := (max 1 (Rold/R))^a
  have hk : 1 ≤ k := Real.one_le_rpow (le_max_left _ _) ha
  have trade := logarithmic_cost_of_new_radius ha hR hOld hH
  refine ⟨sol,sW,k*H,r,A,one_le_mul_of_one_le_of_one_le hk hH,hr,hA,by linarith only [trade,cost],?_⟩
  intro t j hj
  exact (jets t j hj).change_radius ha (zero_lt_one.trans_le hR) (zero_lt_one.trans_le hOld)

end ChaplyginBlowup.Seed
