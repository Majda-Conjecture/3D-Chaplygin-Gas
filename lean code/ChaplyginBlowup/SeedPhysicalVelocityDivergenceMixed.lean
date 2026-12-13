import ChaplyginBlowup.SeedTransverseMixedSoundGradient
import ChaplyginBlowup.SeedClosedDivergenceAllTime
import ChaplyginBlowup.SeedBilinearSeparatedTimeGrades

/-! The term c div u in the scalar remainder of the longitudinal inverse.
The velocity can be an incoming profile or the zero-data transverse
solution; the same field occurs in the differentiated divergence. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem profile_divergence_angular_word {T : ℝ} (hT : 0 < T) {u : SpaceTime × ℝ → Space}
    (j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let g (e : SpaceTime × ℝ) := spatialDivergence (fun y => u (y,e.2)) e.1
    let a (z : SpaceTime) := orderedDerivativeWithin Ω α u (z,θ)
    ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ g Ω ∧
      EqOn (fun z => orderedDerivativeWithin Ω α g (z,θ)) (spatialDivergence a) S := by
  intro S Ω α g a su
  let J (e : SpaceTime × ℝ) := fderiv ℝ (fun x => u ((e.1.1,x),e.2)) e.1.2
  let tr := VectorPotential.coordinateTrace
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have ho : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have sj : ContDiffOn ℝ ∞ J Ω := ((su.fderivWithin ho (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := inc))).congr (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (su.differentiableOn (by simp)))
  have formula (v : Space → Space) (x : Space) : divergence v x = tr (fderiv ℝ v x) := by
    simp only [tr,VectorPotential.coordinateTrace,_root_.sum_apply,comp_apply,apply_apply,
      VectorPotential.divergence_eq_coordinate_sum]
    rfl
  have rep : g = tr ∘ J := funext fun e => formula (fun x => u ((e.1.1,x),e.2)) e.1.2
  refine ⟨rep.symm ▸ tr.contDiff.comp_contDiffOn sj,?_⟩
  intro z hz
  have he : (z,θ) ∈ Ω := ⟨hz,mem_univ θ⟩
  change orderedDerivativeWithin Ω α g (z,θ) = divergence (fun x => a (z.1,x)) z.2
  rw [rep,orderedDerivativeWithin_map ho sj tr α he,formula]
  exact congrArg tr (profile_spatial_derivative_word hT α su he)

theorem profile_sound_times_divergence_mixed {T R A B μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (c : SpaceTime → ℝ) (u : SpaceTime × ℝ → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e (k : ℕ) : ℕ := if k = 0 then 0 else 1
    let a (z : SpaceTime) := orderedDerivativeWithin Ω α u (z,θ)
    let g (y : SpaceTime × ℝ) := spatialDivergence (fun z => u (z,y.2)) y.1
    let D := (∑ l : Fin 3, ‖(EuclideanSpace.proj l : Space →L[ℝ] ℝ)‖)*(4*R*B)
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ u Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) c (t,x)) (A*μ^(e k)) R) →
    (∀ k ≤ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) a (t,x)) (B*μ^(1+e k)) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z =>
      orderedDerivativeWithin Ω α (fun y => c y.1*g y) (z,θ)) (t,x))
      ((2:ℝ)^i*(‖lsmul ℝ ℝ (E := ℝ)‖*A*D)*μ^(1+e i)) (8*R) := by
  intro S Ω α d e a g D sc su gc gu
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (E := ℝ))
  have sa : ContDiffOn ℝ ∞ a S := (orderedDerivativeWithin_contDiffOn ho su α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  obtain ⟨sg,slice⟩ := profile_divergence_angular_word hT j θ su
  obtain ⟨sd,gd⟩ := spatialDivergence_closed_time_grade hT a sa
  let p := lsmul ℝ ℝ (E := ℝ)
  have angle : EqOn (fun z => orderedDerivativeWithin Ω α (fun y => c y.1*g y) (z,θ))
      (fun z => p (c z) (spatialDivergence a z)) S := by
    intro z hz
    have m := closedProfile_angleJet_multiplier hs (p.contDiff.comp_contDiffOn sc) sg j hz θ
    exact m.trans (congrArg (p (c z)) (slice hz))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have prod := bilinear_separated_time_grades p hT (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hR)
    hA hD hμ hu 0 1 i t c (spatialDivergence a) sc sd (fun k hk => by
      simp only [zero_add]
      exact spatialGevreySup_mono (by positivity) hR le_rfl (by linarith only [hR]) (gc k hk))
    (fun k hk => by
      have q := gd t k (mul_nonneg hB (pow_nonneg hμ _)) hR (gu k hk)
      dsimp only [D]
      rwa [show (∑ l : Fin 3, ‖(EuclideanSpace.proj l : Space →L[ℝ] ℝ)‖)*(4*R*B)*μ^(1+e k) =
        (∑ l : Fin 3, ‖(EuclideanSpace.proj l : Space →L[ℝ] ℝ)‖)*(4*R*(B*μ^(1+e k))) by ring])
  have same := funext fun x : Space => orderedDerivativeWithin_congr_eqOn angle (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [same]
  simpa only [Nat.zero_add,show 2*(4*R) = 8*R by ring] using prod

end ChaplyginBlowup.Seed
