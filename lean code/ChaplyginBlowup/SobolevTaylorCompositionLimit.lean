import ChaplyginBlowup.SobolevTaylorLowPassLimit
import ChaplyginBlowup.SobolevTaylorRealLowPass
import ChaplyginBlowup.SobolevTaylorIncrementL2

/-! The nonlinear finite Taylor sums converge to the same real spatial
composition, using the global derivative bound only at order zero. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ContDiff Topology ENNReal SchwartzMap

namespace ChaplyginBlowup.Sobolev

theorem exists_taylorComposition_spatial_limit (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (f : 𝓢(Space,ℝ))
    (term : ℕ → SpatialL2)
    (termRep : ∀ j, (term j : Space → ℂ) =ᵐ[volume] fun x =>
      ((G (taylorLowPassℝ (j+1) f x)-G (taylorLowPassℝ j f x) : ℝ) : ℂ)) :
    ∃ u : SpatialL2, (u : Space → ℂ) =ᵐ[volume] (fun x => ((G (f x)-G (taylorLowPassℝ 0 f x) : ℝ) : ℂ)) ∧
      Tendsto (fun N : ℕ => ∑ j ∈ range N, term j) atTop (𝓝 u) := by
  let S (n : ℕ) := taylorLowPassℝ n f
  let g := f.postcompCLM Complex.ofRealCLM
  let Scomplex (n : ℕ) := taylorLowPass n g
  let a (x : Space) := G (f x)-G (S 0 x)
  have hA : MemLp a 2 volume := (taylorIncrement_memLp_and_norm_le G hG hC (S 0) f
    (S 0).continuous.aestronglyMeasurable f.continuous.aestronglyMeasurable
    ((f.memLp 2 volume).sub ((S 0).memLp 2 volume))
    (Eventually.of_forall fun x t _ => hD (S 0 x+t • (f x-S 0 x)))).1
  have hc : MemLp (fun x : Space => (a x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hA
  let u : SpatialL2 := hc.toLp _
  have hu : (u : Space → ℂ) =ᵐ[volume] (fun x => (a x : ℂ)) := hc.coeFn_toLp
  let sum (n : ℕ) := ∑ j ∈ range n, term j
  refine ⟨u,hu,?_⟩
  have readSum (n : ℕ) : (sum n : Space → ℂ) =ᵐ[volume] fun x => ((G (S n x)-G (S 0 x) : ℝ) : ℂ) := by
    have terms : ∀ᵐ x : Space, ∀ j, term j x = ((G (S (j+1) x)-G (S j x) : ℝ) : ℂ) :=
      ae_all_iff.mpr termRep
    filter_upwards [Lp.coeFn_fun_finsetSum (range n) term,terms] with x hx hj
    rw [hx]
    simp_rw [hj]
    rw [← Complex.ofReal_sum]
    congr 1
    calc
      _ = ∑ j ∈ range n, taylorSegmentAverage G (S j x) (S (j+1) x-S j x) (S (j+1) x-S j x) := by
        refine sum_congr rfl fun j _ => ?_
        rw [taylorSegmentAverage_apply G hG,show S j x+(S (j+1) x-S j x) = S (j+1) x by abel]
      _ = _ := taylorSegmentAverage_sum_eq_sub G hG (fun j => S j x) n
  have error (n : ℕ) : ‖sum n-u‖ ≤ C*‖(Scomplex n).toLp 2 volume-g.toLp 2 volume‖ := by
    let d (x : Space) := G (S n x)-G (f x)
    let δ (x : Space) := S n x-f x
    have hδ : MemLp δ 2 volume := ((S n).memLp 2 volume).sub (f.memLp 2 volume)
    obtain ⟨hErr,hBound⟩ := taylorIncrement_memLp_and_norm_le G hG hC f (S n)
      f.continuous.aestronglyMeasurable (S n).continuous.aestronglyMeasurable hδ
      (Eventually.of_forall fun x t _ => hD (f x+t • (S n x-f x)))
    have hNumer : ‖sum n-u‖ = lpNorm d 2 volume := by
      rw [Lp.norm_def,← toReal_eLpNorm hErr.1]
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_norm_ae
      filter_upwards [Lp.coeFn_sub (sum n) u,readSum n,hu] with x hSub hSum hU
      rw [hSub,Pi.sub_apply,hSum,hU,← Complex.ofReal_sub,Complex.norm_real]
      congr 1
      dsimp only [a,d]
      ring
    have hDenom : ‖(Scomplex n).toLp 2 volume-g.toLp 2 volume‖ = lpNorm δ 2 volume := by
      rw [Lp.norm_def,← toReal_eLpNorm hδ.1]
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_norm_ae
      filter_upwards [Lp.coeFn_sub ((Scomplex n).toLp 2 volume) (g.toLp 2 volume),
        (Scomplex n).coeFn_toLp 2 volume,g.coeFn_toLp 2 volume] with x hSub hS hf
      rw [hSub,Pi.sub_apply,hS,hf,show Scomplex n x = (S n x:ℂ) from (ofReal_taylorLowPassℝ n f x).symm]
      change ‖(S n x:ℂ)-(f x:ℂ)‖ = ‖δ x‖
      rw [← Complex.ofReal_sub,Complex.norm_real]
    rwa [hNumer,hDenom]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hLimit := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_taylorLowPass_toLp g)
  have hUpper : Tendsto (fun n : ℕ => C*‖(Scomplex n).toLp 2 volume-g.toLp 2 volume‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hLimit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => norm_nonneg _) error

end ChaplyginBlowup.Sobolev
