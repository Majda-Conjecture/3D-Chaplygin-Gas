import ChaplyginBlowup.HilbertL2Dominated

/-! Strong L² limits with measurable representatives from a common L² envelope. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace ChaplyginBlowup

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 1900000 in
theorem exists_hilbertL2_limit_of_dominated (u : ℕ → Lp H 2 μ)
    {g : Ω → H} {b : Ω → ℝ} (hb : MemLp b 2 μ)
    (hBd : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ b x)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (g x))) :
    ∃ y : Lp H 2 μ, (y : Ω → H) =ᵐ[μ] g ∧ Tendsto u atTop (𝓝 y) := by
  have hm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => Lp.aestronglyMeasurable (u n)) hLim
  have hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ b x := by
    filter_upwards [hLim,ae_all_iff.mpr hBd] with x hx hxb
    exact le_of_tendsto hx.norm (Eventually.of_forall hxb)
  let hLp := hb.mono' hm hg
  let y := hLp.toLp g
  have hy : (y : Ω → H) =ᵐ[μ] g := hLp.coeFn_toLp
  let e (n : ℕ) := u n - y
  let B (x : Ω) := (2 * ‖b x‖)^2
  have hB : Integrable B μ := by
    have h := ((memLp_two_iff_integrable_sq_norm hb.1).mp hb).const_mul ((2:ℝ)^2)
    simpa only [B,mul_pow] using h
  have hE (n : ℕ) : (e n : Ω → H) =ᵐ[μ] fun x => u n x - g x := by
    filter_upwards [Lp.coeFn_sub (u n) y,hy] with x hx h
    exact hx.trans (congrArg (u n x - ·) h)
  have hBound (n : ℕ) : ∀ᵐ x ∂μ, ‖e n x‖^2 ≤ B x := by
    filter_upwards [hE n,hBd n,hg] with x he hu hx
    rw [he]
    have hn : ‖u n x - g x‖ ≤ 2*‖b x‖ := calc
      _ ≤ ‖u n x‖ + ‖g x‖ := norm_sub_le .. 
      _ ≤ b x + b x := add_le_add hu hx
      _ ≤ 2 * ‖b x‖ := by
        rw [two_mul,Real.norm_eq_abs]
        exact add_le_add (le_abs_self _) (le_abs_self _)
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hzero : ∀ᵐ x ∂μ, Tendsto (fun n => e n x) atTop (𝓝 (0:H)) := by
    filter_upwards [hLim,ae_all_iff.mpr hE] with x hx he
    have ht : Tendsto (fun n => u n x - g x) atTop (𝓝 (0:H)) := by
      simpa only [sub_self] using hx.sub_const (g x)
    exact ht.congr' (Eventually.of_forall fun n => (he n).symm)
  refine ⟨y,hy,?_⟩
  have h := tendsto_hilbertL2_zero_of_dominated e B hB hBound hzero
  simpa only [e,sub_add_cancel,zero_add] using h.add (tendsto_const_nhds (x := y))

end ChaplyginBlowup
