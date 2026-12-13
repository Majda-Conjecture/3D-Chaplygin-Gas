import ChaplyginBlowup.SeedWeightedStateClass

/-! Extract the weighted velocity norms consumed by the particle estimates
from the original physical state, with its own constants at every order. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

theorem WeightedSeedStateClass.velocity_spatial_jets {T aw R B : ℝ} {flow : Flow}
    (state : WeightedSeedStateClass flow T aw R B)
    (sm : ContDiffOn ℝ ∞ (fun z : SpaceTime => (flow.v z.1 z.2,(flow.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space))) :
    let ν := densityMeasure fun x => (conjugatingWeight aw R x)^2
    ∃ H K A : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ B ∧
      ∀ m (t : Icc (0:ℝ) T),
        let D := iteratedFDeriv ℝ m (flow.v t)
        let cap := H*K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16)
        MemLp D 2 ν ∧ lpNorm D 2 ν ≤ cap ∧ ∀ x, conjugatingWeight aw R x*‖D x‖ ≤ cap := by
  intro ν
  obtain ⟨ζ,H,K,A,_,matchState,_,oneH,oneK,nonneg,price,words⟩ := state
  let L := WithLp.sndL 2 ℝ ℝ Space
  have contract : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u
  refine ⟨H,K,A,oneH,oneK,nonneg,price,?_⟩
  intro m t D cap
  have smooth := sm.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have smoothState : ContDiff ℝ ∞ (ζ 0 t) := by
    have id : ζ 0 t = fun x => flowSoundField flow (t,x) := funext (matchState t)
    rw [id]
    exact energyPairMap.contDiff.comp ((smooth.snd.sub contDiff_const).prodMk smooth.fst)
  have projection : flow.v t = L ∘ (ζ 0 t) :=
    funext (fun x => (congrArg (fun y : AcousticFibre => y.snd) (matchState t x)).symm)
  let J := iteratedFDeriv ℝ m (ζ 0 t)
  have point (x : Space) : ‖D x‖ ≤ ‖J x‖ := by
    change ‖iteratedFDeriv ℝ m (flow.v t) x‖ ≤ _
    rw [projection,L.iteratedFDeriv_comp_left smoothState.contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
    exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) contract)
  have measureD : AEStronglyMeasurable D ν :=
    (contDiff_infty.mp smooth.fst m).continuous_iteratedFDeriv'.aestronglyMeasurable
  obtain ⟨member,size,weighted⟩ := words 0 m t
  have memberD := member.of_le measureD (Eventually.of_forall point)
  refine ⟨memberD,?_,fun x => (mul_le_mul_of_nonneg_left (point x)
    (conjugatingWeight_pos aw R x).le).trans (weighted x)⟩
  exact ((lpNorm_mono_real member.norm point).trans_eq (lpNorm_norm member.1 2)).trans size

end ChaplyginBlowup.Seed
