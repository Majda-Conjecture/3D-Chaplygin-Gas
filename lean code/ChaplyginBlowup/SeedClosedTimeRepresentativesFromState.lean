import ChaplyginBlowup.SeedWeightedStateClass

/-! Identify both time jets of the corrected state on the actual
closed slab, including the two endpoints. Smoothness of every spatial
slice is then available for the velocity and its first time derivative. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

theorem WeightedSeedStateClass.closed_time_representatives {T aw R B : ℝ} {f : Flow}
    (ht : 0 < T) (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let timeJet (u : SpaceTime → AcousticFibre) (z : SpaceTime) := fderivWithin ℝ u S z (1,0)
    let F := flowSoundField f
    ∃ (ζ : Fin 3 → ℝ → Space → AcousticFibre) (H K A : ℝ),
      ContDiff ℝ 2 (fun y : SpaceTime => ζ 0 y.1 y.2) ∧
      (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
      (∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y : SpaceTime => ζ i y.1 y.2) S) ∧
      (∀ (t : I) x, ζ 0 t x = F (t,x) ∧ ζ 1 t x = timeJet F (t,x) ∧ ζ 2 t x = timeJet (timeJet F) (t,x)) ∧
      1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ B ∧
      ∀ i m (t : I),
        let ν := densityMeasure fun x => conjugatingWeight aw R x ^ 2
        let J := iteratedFDeriv ℝ m (ζ i t)
        let M := H*K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16)
        MemLp J 2 ν ∧ lpNorm J 2 ν ≤ M ∧ ∀ x, conjugatingWeight aw R x*‖J x‖ ≤ M := by
  intro I S D F
  obtain ⟨ζ,H,K,A,smoothExt,initial,rates,oneH,oneK,pa,price,bounds⟩ := state
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have smF : ContDiffOn ℝ ∞ F S :=
    energyPairMap.contDiff.comp_contDiffOn ((smooth.snd.sub contDiffOn_const).prodMk smooth.fst)
  have step {u : SpaceTime → AcousticFibre} (sm : ContDiffOn ℝ ∞ u S) : ContDiffOn ℝ ∞ (D u) S :=
    (sm.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have rate {u : SpaceTime → AcousticFibre} (sm : ContDiffOn ℝ ∞ u S) (t : I) (x : Space) :
      HasDerivWithinAt (fun s : ℝ => u (s,x)) (D u (t,x)) I (t:ℝ) := by
    have path : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I (t:ℝ) :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
    have pathMap : MapsTo (fun s : ℝ => (s,x)) I S := fun _ h => ⟨h,mem_univ _⟩
    exact ((sm.differentiableOn (by simp)) (t,x) ⟨t.property,mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      (t:ℝ) path pathMap
  have identify (i : Fin 2) {u : SpaceTime → AcousticFibre} (sm : ContDiffOn ℝ ∞ u S)
      (previous : ∀ (t : I) x, ζ i.castSucc t x = u (t,x)) :
      ∀ (t : I) x, ζ i.succ t x = D u (t,x) := by
    intro t x
    have raw : HasDerivWithinAt (fun s : ℝ => u (s,x)) (ζ i.succ t x) I (t:ℝ) :=
      (rates i t x).hasDerivWithinAt.congr_of_mem (fun s h => (previous ⟨s,h⟩ x).symm) t.property
    have unique := uniqueDiffOn_Icc ht t t.property
    exact (raw.derivWithin unique).symm.trans ((rate sm t x).derivWithin unique)
  have first : ∀ (t : I) x, ζ 1 t x = D F (t,x) := identify 0 smF initial
  have second : ∀ (t : I) x, ζ 2 t x = D (D F) (t,x) := identify 1 (step smF) first
  refine ⟨ζ,H,K,A,smoothExt,rates,?_,fun t x => ⟨initial t x,first t x,second t x⟩,
    oneH,oneK,pa,price,bounds⟩
  intro i
  fin_cases i
  · exact smF.congr (fun y hy => initial ⟨y.1,hy.1⟩ y.2)
  · exact (step smF).congr (fun y hy => first ⟨y.1,hy.1⟩ y.2)
  · exact (step (step smF)).congr (fun y hy => second ⟨y.1,hy.1⟩ y.2)

end ChaplyginBlowup.Seed
