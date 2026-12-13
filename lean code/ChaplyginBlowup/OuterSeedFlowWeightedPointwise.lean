import ChaplyginBlowup.SeedWeightedTwoDerivativeEmbedding
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.OuterSeedFirstRayWeightedDisplacement

/-! The two-derivative weighted embedding in the physical flow class
also gives bounds on the true spatial derivative tensors. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic

private theorem norm_ordered_spatial_word_le_tensor
    {f : Space → Space} (hf : ContDiff ℝ ∞ f) (l : List (Fin 3)) (x : Space) :
    ‖orderedDerivative (l.map axis) f x‖ ≤ ‖iteratedFDeriv ℝ l.length f x‖ := by
  have hRead := iteratedFDeriv_apply_coordinateWord l.length l.get hf x
  rw [List.ofFn_get] at hRead
  rw [← hRead]
  have hAxis (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
  simpa only [hAxis,prod_const_one,mul_one] using
    (iteratedFDeriv ℝ l.length f x).le_opNorm (fun i => axis (l.get i))

set_option maxHeartbeats 13000000 in
/-- At spatial order `n`, the weighted physical operator norm costs the
same spatial orders `n,n+1,n+2` in weighted `L²`. The factor `3^n`
converts coordinate words back to the operator norm. -/
theorem exists_weighted_iteratedFDeriv_sup_of_two_more_orders :
    ∃ C : ℝ, 0 < C ∧ ∀ {aw R M : ℝ}, 0 ≤ aw → aw ≤ (3:ℝ)/2 → 1 ≤ R → 0 ≤ M →
      ∀ (n : ℕ) {f : Space → Space}, ContDiff ℝ ∞ f →
      let ν := densityMeasure fun x => (conjugatingWeight aw R x)^2
      (∀ k, n ≤ k → k ≤ n+2 →
        MemLp (iteratedFDeriv ℝ k f) 2 ν ∧ lpNorm (iteratedFDeriv ℝ k f) 2 ν ≤ M) →
      ∀ x, conjugatingWeight aw R x*‖iteratedFDeriv ℝ n f x‖ ≤ C*(3:ℝ)^n*M := by
  obtain ⟨C,hC,embed⟩ := exists_seed_weighted_sobolev_sup_two (E := Space)
  refine ⟨C,hC,?_⟩
  intro aw R M haw haw' hR hM n f hf ν hJets x
  have hWord (w : Fin n → Fin 3) :
      conjugatingWeight aw R x*‖orderedDerivative ((List.ofFn w).map axis) f x‖ ≤ C*M := by
    let l := List.ofFn w
    let f₀ := orderedDerivative (l.map axis) f
    have hf₀ : ContDiff ℝ ∞ f₀ := contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ (l.map axis) hf.contDiffOn)
    apply embed haw haw' hR hM hf₀ _ x
    intro b hb
    let m := (b++l).length
    have hRead : orderedDerivative (b.map axis) f₀ = orderedDerivative ((b++l).map axis) f := by
      rw [List.map_append,orderedDerivative_append_eq]
    have hlo : n ≤ m := by simp [m,l]
    have hhi : m ≤ n+2 := by
      simp only [m,List.length_append,l,List.length_ofFn]
      omega
    obtain ⟨hMem,hNorm⟩ := hJets m hlo hhi
    have hPoint (y : Space) :
        ‖orderedDerivative (b.map axis) f₀ y‖ ≤ ‖iteratedFDeriv ℝ m f y‖ := by
      rw [hRead]
      exact norm_ordered_spatial_word_le_tensor hf (b++l) y
    have hCont : Continuous (orderedDerivative (b.map axis) f₀) :=
      continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (b.map axis)
        hf₀.contDiffOn).continuousOn
    exact ⟨hMem.of_le hCont.aestronglyMeasurable (Filter.Eventually.of_forall hPoint),
      ((lpNorm_mono_real hMem.norm hPoint).trans_eq (lpNorm_norm hMem.1 2)).trans hNorm⟩
  calc
    _ ≤ conjugatingWeight aw R x*∑ w : Fin n → Fin 3,
        ‖orderedDerivative ((List.ofFn w).map axis) f x‖ :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sum_coordinateWord n hf x)
        (conjugatingWeight_pos aw R x).le
    _ ≤ ∑ _w : Fin n → Fin 3, C*M := by
      rw [mul_sum]
      exact sum_le_sum fun w _ => hWord w
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring

set_option maxHeartbeats 17500000 in
/-- Every higher spatial derivative of the actual flow from `s` to `t`
has the weighted pointwise bound with a loss of two velocity orders.
With `t=0` the map is the same inverse particle map of the first ray. -/
theorem exists_first_ray_weighted_spatial_tensor_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ S ℓ K aw R budget : ℝ} {f : Flow},
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => f.v z.1 z.2)) →
      1 ≤ K → 0 ≤ aw → aw ≤ (3:ℝ)/2 → 1 ≤ R →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let Ω := I ×ˢ (univ : Set Space)
      WeightedSeedStateClass f T aw R budget →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹)) Ω →
      ∃ H rv A : ℝ, 1 ≤ H ∧ 1 ≤ rv ∧ 0 ≤ A ∧ Real.log H+Real.log rv+A ≤ budget ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ (s t : I) x,
          let Y (y : Space) := ray.maps t ((ray.maps s).symm y)
          conjugatingWeight aw R x*‖iteratedFDeriv ℝ n Y x‖ ≤
            C*(3:ℝ)^n*parentWeightedDisplacementCost T K aw R H rv A (n+2) := by
  obtain ⟨C,hC,embed⟩ := exists_weighted_iteratedFDeriv_sup_of_two_more_orders
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K aw R budget f ray hK haw haw' hR T I Ω state sm
  have hp : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨H,rv,A,hH,hrv,hA,hCost,hL2⟩ := ray.weighted_displacement_of_seed_state hK haw hp state sm
  refine ⟨H,rv,A,hH,hrv,hA,hCost,?_⟩
  intro n hn s t x Y
  let F (y : Space) := Y y-y
  let M := parentWeightedDisplacementCost T K aw R H rv A (n+2)
  have hPosT : 0 < T := ray.time_pos
  have hM : 0 ≤ M := by
    dsimp only [M,parentWeightedDisplacementCost,DerivativeWeight.weight]
    positivity
  have hForward : ContDiff ℝ ∞ (ray.maps t : Space → Space) := ray.smooth_forward.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have hBackward : ContDiff ℝ ∞ ((ray.maps s).symm : Space → Space) := ray.smooth_inverse.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun y => ⟨s.property,mem_univ y⟩)
  have hY : ContDiff ℝ ∞ Y := hForward.comp hBackward
  have hF : ContDiff ℝ ∞ F := hY.sub contDiff_id
  have hEq : iteratedFDeriv ℝ n F x = iteratedFDeriv ℝ n Y x := by
    change iteratedFDeriv ℝ n (Y-id) x = _
    rw [iteratedFDeriv_sub (contDiff_infty.mp hY n) (contDiff_id : ContDiff ℝ n (id : Space → Space))]
    simp only [Pi.sub_apply,iteratedFDeriv_spaceId_eq_zero hn,sub_zero]
  rw [← hEq]
  apply embed haw haw' hR hM n hF _ x
  intro k hk hk'
  let j : Fin (n+2) := ⟨k-1,by omega⟩
  have hj : j.val+1 = k := by dsimp only [j]; omega
  let ν := densityMeasure fun y => (conjugatingWeight aw R y)^2
  have raw : MemLp (iteratedFDeriv ℝ (j.val+1) F) 2 ν ∧
      lpNorm (iteratedFDeriv ℝ (j.val+1) F) 2 ν ≤ M :=
    hL2 (n+2) (by omega) j s t
  rw [hj] at raw
  exact raw

end ChaplyginBlowup.Seed
