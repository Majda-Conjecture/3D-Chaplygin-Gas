import ChaplyginBlowup.SeedClosedTimeRepresentativesFromState
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! In the seed estimate `eq:round7-exact-seed-class`, read the velocity
and its first two one-sided time derivatives from the same physical state.
All spatial orders and both time endpoints use the same three constants. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

theorem WeightedSeedStateClass.physical_velocity_time_jets {T aw R B : ℝ} {f : Flow}
    (hT : 0 < T) (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight aw R x ^ 2
    ∃ H K A : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ B ∧
      ∀ (i : Fin 3) (m : ℕ) (t : I),
        let J := iteratedFDeriv ℝ m (fun x => iteratedDerivWithin i.val (fun r => f.v r x) I (t:ℝ))
        let cap := H*K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16)
        MemLp J 2 ν ∧ lpNorm J 2 ν ≤ cap ∧ ∀ x, conjugatingWeight aw R x*‖J x‖ ≤ cap := by
  intro I ν
  obtain ⟨ζ,H,K,A,_,rates,js,ids,hH,hK,hA,price,est⟩ := state.closed_time_representatives hT smooth
  let L := WithLp.sndL 2 ℝ ℝ Space
  let v (i : Fin 3) (t : ℝ) (x : Space) := iteratedDerivWithin i.val (fun s => f.v s x) I t
  have id₀ (t : I) (x : Space) : v 0 t x = L (ζ 0 t x) := by
    simp only [v,Fin.val_zero,iteratedDerivWithin_zero]
    exact (congrArg (fun y : AcousticFibre => y.snd) (ids t x).1).symm
  have advance (i : Fin 2) (prev : ∀ (t : I) x, v i.castSucc t x = L (ζ i.castSucc t x)) :
      ∀ (t : I) x, v i.succ t x = L (ζ i.succ t x) := by
    intro t x
    have hd : HasDerivWithinAt (fun s => v i.castSucc s x) (L (ζ i.succ t x)) I (t:ℝ) :=
      (L.hasFDerivAt.comp_hasDerivAt (t:ℝ) (rates i t x)).hasDerivWithinAt.congr_of_mem
        (fun s hs => prev ⟨s,hs⟩ x) t.property
    exact (show iteratedDerivWithin (i.val+1) (fun r => f.v r x) I (t:ℝ) = _ by
      rw [iteratedDerivWithin_succ]
      exact hd.derivWithin (uniqueDiffOn_Icc hT t t.property))
  have id₁ : ∀ (t : I) x, v 1 t x = L (ζ 1 t x) := advance 0 id₀
  have id₂ : ∀ (t : I) x, v 2 t x = L (ζ 2 t x) := advance 1 id₁
  have ident (i : Fin 3) (t : I) : v i t = L ∘ ζ i t := by
    fin_cases i
    · exact funext (id₀ t)
    · exact funext (id₁ t)
    · exact funext (id₂ t)
  have op : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    exact fun u => (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u).trans_eq (one_mul _).symm
  refine ⟨H,K,A,hH,hK,hA,price,?_⟩
  intro i m t J cap
  have sj : ContDiff ℝ ∞ (ζ i t) := (js i).comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x : Space => ⟨t.property,mem_univ x⟩)
  have sv : ContDiff ℝ ∞ (v i t) := by rw [ident i t]; exact L.contDiff.comp sj
  let Q := iteratedFDeriv ℝ m (ζ i t)
  have point (x : Space) : ‖J x‖ ≤ ‖Q x‖ := by
    change ‖iteratedFDeriv ℝ m (v i t) x‖ ≤ _
    rw [ident i t,L.iteratedFDeriv_comp_left sj.contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
    exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) op)
  have meas : AEStronglyMeasurable J ν :=
    (contDiff_infty.mp sv m).continuous_iteratedFDeriv'.aestronglyMeasurable
  obtain ⟨mem,size,bound⟩ := est i m t
  refine ⟨mem.of_le meas (Eventually.of_forall point),?_,?_⟩
  · exact ((lpNorm_mono_real mem.norm point).trans_eq (lpNorm_norm mem.1 2)).trans size
  · exact fun x => (mul_le_mul_of_nonneg_left (point x) (conjugatingWeight_pos aw R x).le).trans (bound x)

end ChaplyginBlowup.Seed
