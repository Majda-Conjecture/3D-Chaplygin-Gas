import ChaplyginBlowup.SeedPhysicalVelocityTimeJets
import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.DerivativeWeight

/-! The closed-slab time words of the exact seed have the spatial tensor
bounds read from its original weighted time traces. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup

open Acoustic

/-- Identify the time words on the closed physical slab with the
one-variable within derivatives, including both endpoints. -/
theorem orderedDerivativeWithin_slab_timeSlice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {u : SpaceTime → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ u S →
    ∀ i (t : I) x, orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) u (t,x) =
      iteratedDerivWithin i (fun s => u (s,x)) I (t:ℝ) := by
  intro I S hu i
  have hI := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  induction i with
  | zero => exact fun _ _ => rfl
  | succ i ih =>
    intro t x
    let W := orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) u
    have hW := orderedDerivativeWithin_contDiffOn hS hu (List.replicate i ((1,0):SpaceTime))
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ x⟩
    have hD := (hW.differentiableOn (by simp) (t,x) hz).hasFDerivWithinAt
    have line : HasDerivWithinAt (fun r : ℝ => (r,x)) (1,0) I t :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const (t:ℝ) I x)
    have hMap : MapsTo (fun r : ℝ => (r,x)) I S := fun _ hs => ⟨hs,mem_univ x⟩
    have hComp := hD.comp_hasDerivWithinAt (t:ℝ) line hMap
    have hEq : EqOn (fun r => W (r,x)) (fun r => iteratedDerivWithin i (fun s => u (s,x)) I r) I :=
      fun r hr => ih ⟨r,hr⟩ x
    rw [List.replicate_succ,orderedDerivativeWithin,iteratedDerivWithin_succ]
    exact ((hComp.congr (fun r hr => (hEq hr).symm) (hEq t.property).symm).derivWithin
      (hI t t.property)).symm

namespace Seed

open DerivativeWeight

/-- Read all spatial derivatives at the first three actual Eulerian
velocity time grades using the seed's original constants. -/
theorem WeightedSeedStateClass.closed_velocity_time_tensor_bounds {T aw R B : ℝ} {f : Flow}
    (hT : 0 < T) (haw : 0 ≤ aw) (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let v (z : SpaceTime) := f.v z.1 z.2
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ B ∧
      ∀ j ≤ 2, ∀ n (t : I) x,
        ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin S (List.replicate j ((1,0):SpaceTime)) v (t,y)) x‖ ≤
          H*weight n A r := by
  intro I S v
  have jets := state.physical_velocity_time_jets hT smooth
  rcases jets with ⟨H,r,A,hH,hr,hA,hLog,hBounds⟩
  refine ⟨H,r,A,hH,hr,hA,hLog,?_⟩
  intro j hj n t x
  let i : Fin 3 := ⟨j,by omega⟩
  have hEq : (fun y => orderedDerivativeWithin S (List.replicate j ((1,0):SpaceTime)) v (t,y)) =
      fun y => iteratedDerivWithin i.val (fun s => f.v s y) I (t:ℝ) :=
    funext fun y => orderedDerivativeWithin_slab_timeSlice hT smooth.fst j t y
  rw [hEq]
  have hW : 1 ≤ conjugatingWeight aw R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  exact (le_mul_of_one_le_left (norm_nonneg _) hW).trans
    (by simpa only [weight,mul_assoc] using (hBounds i n t).2.2 x)

end Seed
end ChaplyginBlowup
