import ChaplyginBlowup.CompactFourierApproximation
import ChaplyginBlowup.WeightedCutoffJetLimit

/-! For the smooth physical fields used in the construction, the compact
smooth approximants preserve the pointwise bound and converge in the
same real Sobolev norm. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace ChaplyginBlowup.Sobolev

theorem exists_compact_schwartz_approximants_at_real_order {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (h₂ : ∀ j, MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure Space))
    {B s : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (m : ℕ) (hsm : s ≤ (m:ℝ))
    {u g : SpatialL2} (hu : (u : Space → ℂ) =ᵐ[volume] fun x => (f x : ℂ))
    (hg : IsWeightedTransform s u g) :
    ∃ F : ℕ → 𝓢(Space,ℝ), ∃ U G : ℕ → SpatialL2,
      (∀ n x, ‖F n x‖ ≤ B) ∧
      (∀ n, (U n : Space → ℂ) =ᵐ[volume] fun x => (F n x : ℂ)) ∧
      (∀ n, IsWeightedTransform s (U n) (G n)) ∧
      Tendsto U atTop (𝓝 u) ∧ Tendsto G atTop (𝓝 g) := by
  let R (n : ℕ) := (n:ℝ)+1
  let fn (n : ℕ) := fun x => Acoustic.outerCutoff (R n) x • f x
  have hR (n : ℕ) : 0 < R n := by dsimp only [R]; positivity
  have smooth (n : ℕ) : ContDiff ℝ ∞ (fn n) := (Acoustic.outerCutoff_smooth (R n)).smul hf
  have compact (n : ℕ) : HasCompactSupport (fn n) := (Acoustic.outerCutoff_compact (hR n)).smul_right
  let F (n : ℕ) : 𝓢(Space,ℝ) := (compact n).toSchwartzMap (smooth n)
  choose U G read weightRead _ using fun n => exists_weighted_transform_of_compact s (smooth n) (compact n)
  refine ⟨F,U,G,?_,read,weightRead,?_,?_⟩
  · intro n x
    have hχ := Acoustic.outerCutoff_range (R n) x
    change ‖Acoustic.outerCutoff (R n) x • f x‖ ≤ B
    rw [norm_smul,Real.norm_of_nonneg hχ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans (hB x)
  · have hn (n : ℕ) : (U n-u : SpatialL2) =ᵐ[volume] (fun x => ((fn n x-f x : ℝ):ℂ)) := by
      filter_upwards [Lp.coeFn_sub (U n) u,read n,hu] with x hSub hRead hU
      rw [hSub,Pi.sub_apply,hRead,hU,Complex.ofReal_sub]
    have readError (n : ℕ) :
        eLpNorm (fun x => U n x-u x) 2 (volume : Measure Space) =
          eLpNorm (fun x => fn n x-f x) 2 volume := by
      apply eLpNorm_congr_norm_ae
      filter_upwards [hn n,Lp.coeFn_sub (U n) u] with x hDiff hSub
      rw [← Pi.sub_apply,← hSub,hDiff,Complex.norm_real]
    have hZero (n : ℕ) : eLpNorm (fun x => iteratedFDeriv ℝ 0 (fn n) x-iteratedFDeriv ℝ 0 f x) 2
        (volume : Measure Space) = eLpNorm (fun x => fn n x-f x) 2 volume := by
      apply eLpNorm_congr_norm_ae
      filter_upwards with x
      rw [← Pi.sub_apply, ← iteratedFDeriv_sub ((smooth n).of_le (by simp)) (hf.of_le (by simp)),
        norm_iteratedFDeriv_zero]
      rfl
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U u).mpr
    change Tendsto (fun n => eLpNorm (fun x => U n x-u x) 2 (volume : Measure Space)) atTop (𝓝 0)
    simp only [readError,← hZero]
    exact reference_cutoff_jets_converge_measure (volume : Measure Space) hf h₂ 0
  · apply Metric.tendsto_nhds.2
    intro ε hε
    let δ := ε/(2*(2:ℝ)^m)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hEach (j : ℕ) : ∀ᶠ n : ℕ in atTop,
        eLpNorm (fun x => iteratedFDeriv ℝ j (fn n) x-iteratedFDeriv ℝ j f x) 2
          (volume : Measure Space) < ENNReal.ofReal δ :=
      (reference_cutoff_jets_converge_measure volume hf h₂ j).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
    filter_upwards [(eventually_all_finset (Finset.range (m+1))).mpr (fun j _ => hEach j)] with n hn
    obtain ⟨W,H,hW,hH,_,hErr⟩ := Gluing.exists_compact_fourier_projection_near
      hf (smooth n) (compact n) (ContinuousLinearMap.id ℝ ℝ) (fun _ => le_rfl) m hsm hδ.le
      (fun j hj => (hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).le)
      u g hu hg
    have hWU : W = U n := Lp.ext (hW.trans (read n).symm)
    rw [hWU] at hH
    have hHG : H = G n := Lp.ext (hH.trans (weightRead n).symm)
    rw [dist_eq_norm,← hHG]
    refine hErr.trans_lt ?_
    have he : (2:ℝ)^m*δ = ε/2 := by dsimp only [δ]; field_simp
    rw [he]
    exact half_lt_self hε

end ChaplyginBlowup.Sobolev
