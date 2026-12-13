import ChaplyginBlowup.SeedPeriodicSourceDerivativeSlices
import ChaplyginBlowup.SeedClosedTimeFiniteSum
import ChaplyginBlowup.WeightedSlabJetNorm

/-! Mixed Gevrey estimates of sums of physical source terms, including
the two time endpoints. The amplitude is the sum of the amplitudes of
the actual terms at the selected time and angle. -/
noncomputable section
open Set Finset
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem profileTimeAngleSlice_finset_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T R : ℝ} (hT : 0 < T) (s : Finset ι) (U : ι → SpaceTime × ℝ → E) (A : ι → ℝ)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    (∀ k ∈ s, ContDiffOn ℝ ∞ (U k) Ω) →
    (∀ k ∈ s, SpatialGevreyL2 (profileTimeAngleSlice T (U k) t i j θ) (A k) R) →
    SpatialGevreyL2 (profileTimeAngleSlice T (fun y => ∑ k ∈ s, U k y) t i j θ) (∑ k ∈ s, A k) R := by
  intro S Ω smooth bounds
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let d := List.replicate i ((1,0):SpaceTime)
  let F (k : ι) (z : SpaceTime) := orderedDerivativeWithin Ω α (U k) (z,θ)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (E := ℝ))
  have sF (k : ι) (hk : k ∈ s) : ContDiffOn ℝ ∞ (F k) S :=
    (orderedDerivativeWithin_contDiffOn ho (smooth k hk) α).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have eq : (fun y => ∑ k ∈ s, U k y) = ∑ k ∈ s, U k := by
    funext y
    simp only [Finset.sum_apply]
  have angle : EqOn (fun z => orderedDerivativeWithin Ω α (fun y => ∑ k ∈ s, U k y) (z,θ))
      (fun z => ∑ k ∈ s, F k z) S := by
    rw [eq]
    exact fun _ hz => orderedDerivativeWithin_finsetSum ho U s smooth α ⟨hz,mem_univ θ⟩
  have slice : profileTimeAngleSlice T (fun y => ∑ k ∈ s, U k y) t i j θ =
      (fun x => orderedDerivativeWithin S d (fun z => ∑ k ∈ s, F k z) (t,x)) :=
    funext fun x => orderedDerivativeWithin_congr_eqOn angle d (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [slice]
  exact closedWord_sum_spatial_grade hT t d s F A sF bounds

end ChaplyginBlowup.Seed
