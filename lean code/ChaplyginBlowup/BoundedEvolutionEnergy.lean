import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Energy estimates for differentiable real Hilbert-space trajectories. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 1100000 in
/-- The bound uses only a one-sided quadratic bound on the evolution operator.
In particular, it is uniform for bounded regularisations whose operator norms diverge. -/
theorem norm_le_of_evolution_quadratic_bound {T C : ℝ} (hT : 0 ≤ T)
    (hC : 0 ≤ C) {u F : ℝ → H} {A : ℝ → H →L[ℝ] H}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A t (u t) + F t) t)
    (hF : ContinuousOn F (Icc 0 T))
    (hA : ∀ t ∈ Icc 0 T, ∀ z, ⟪z,A t z⟫ ≤ C * ‖z‖ ^ 2) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤
      Real.exp (C*t) * (‖u 0‖ + ∫ s in 0..t, Real.exp (-(C*s)) * ‖F s‖) := by
  let expWeight (s : ℝ) := Real.exp (-(C*s))
  let p : ℝ → ℝ := fun s => (projIcc 0 T hT s : ℝ)
  have hpm (s : ℝ) : p s ∈ Icc 0 T := (projIcc 0 T hT s).property
  have hp_id (s : ℝ) (hs : s ∈ Icc 0 T) : p s = s := by
    simp only [p, projIcc_of_mem hT hs]
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hFp : Continuous (F ∘ p) :=
    continuousOn_univ.mp (hF.comp hp.continuousOn fun s _ => hpm s)
  let g (s : ℝ) := expWeight s * ‖F (p s)‖
  have hg : Continuous g :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id').neg)).mul hFp.norm
  have hg_slab (s : ℝ) (hs : s ∈ Icc 0 T) : g s = expWeight s * ‖F s‖ := by
    change expWeight s * ‖F (p s)‖ = _
    rw [hp_id s hs]
  let G (s : ℝ) := ∫ r in 0..s, g r
  have hG (s : ℝ) : HasDerivAt G (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      (hg.stronglyMeasurableAtFilter volume (𝓝 s)) hg.continuousAt
  have hE (s : ℝ) : HasDerivAt expWeight (-C * expWeight s) s := by
    have hL : HasDerivAt (fun x : ℝ => -C * x) (-C) s := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul (-C))
    have h : HasDerivAt expWeight (expWeight s * -C) s := by
      simpa only [expWeight,neg_mul] using hL.exp
    exact (mul_comm (expWeight s) (-C)) ▸ h
  intro t ht
  have hI : G t = ∫ s in 0..t, expWeight s * ‖F s‖ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hg_slab s ⟨hs.1,hs.2.trans ht.2⟩
  have hpos : ∀ ε > 0, expWeight t * ‖u t‖ ≤
      Real.sqrt (‖u 0‖^2 + ε^2) + G t := by
    intro ε hε
    let r (s : ℝ) := Real.sqrt (‖u s‖^2 + ε^2)
    have hrad (s : ℝ) : 0 < ‖u s‖^2 + ε^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
    have hr (s : ℝ) : 0 < r s := Real.sqrt_pos.2 (hrad s)
    have hrsq (s : ℝ) : r s ^ 2 = ‖u s‖^2 + ε^2 := Real.sq_sqrt (hrad s).le
    have hnorm (s : ℝ) : ‖u s‖ ≤ r s := by
      nlinarith only [hrsq s, sq_nonneg ε, hr s, norm_nonneg (u s)]
    have hder (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt r (⟪u s,A s (u s) + F s⟫ / r s) s := by
      convert ((hu s hs).norm_sq.add_const (ε^2)).sqrt (hrad s).ne' using 1
      change _ = (2 * _) / (2 * r s)
      field_simp
    have hbound (s : ℝ) (hs : s ∈ Icc 0 T) :
        ⟪u s,A s (u s) + F s⟫ / r s ≤ C * r s + ‖F s‖ := by
      apply (div_le_iff₀ (hr s)).2
      have hsq : ‖u s‖ ^ 2 ≤ r s ^ 2 := by linarith only [hrsq s, sq_nonneg ε]
      have hpart := mul_le_mul_of_nonneg_left hsq hC
      have hforces := mul_le_mul_of_nonneg_right (hnorm s) (norm_nonneg (F s))
      have hcs := real_inner_le_norm (u s) (F s)
      rw [inner_add_right]
      nlinarith only [hA s hs (u s),hpart,hforces,hcs]
    let compare (s : ℝ) := G s - expWeight s * r s
    have hcomp (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt compare (expWeight s * (C * r s + ‖F s‖ -
          ⟪u s,A s (u s) + F s⟫ / r s)) s := by
      have h := (hG s).sub ((hE s).mul (hder s hs))
      have he : g s - ((-C * expWeight s) * r s +
          expWeight s * (⟪u s,A s (u s) + F s⟫ / r s)) =
          expWeight s * (C * r s + ‖F s‖ - ⟪u s,A s (u s) + F s⟫ / r s) := by
        rw [hg_slab s hs]
        ring
      exact he ▸ h
    have hm : MonotoneOn compare (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => (hcomp s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hcomp s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hcomp s (interior_subset hs)).deriv]
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hbound s (interior_subset hs))))
    have hi := hm ⟨le_rfl,hT⟩ ht ht.1
    have hinit : compare 0 = -r 0 := by simp [compare,G,expWeight]
    rw [hinit] at hi
    change -r 0 ≤ G t - expWeight t * r t at hi
    have hc := mul_le_mul_of_nonneg_left (hnorm t) (Real.exp_pos (-(C*t))).le
    linarith only [hi,hc]
  have hcε : Continuous (fun ε : ℝ => Real.sqrt (‖u 0‖^2 + ε^2) + G t) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).add continuous_const
  have hf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), expWeight t * ‖u t‖ ≤
      Real.sqrt (‖u 0‖^2 + ε^2) + G t :=
    (eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0).mono fun ε he => hpos ε he
  have hlim : Tendsto (fun ε : ℝ => Real.sqrt (‖u 0‖^2 + ε^2) + G t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (‖u 0‖^2 + (0:ℝ)^2) + G t)) :=
    hcε.continuousWithinAt
  have hl := ge_of_tendsto hlim hf
  have hl' : expWeight t * ‖u t‖ ≤ ‖u 0‖ + G t := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0),add_zero,Real.sqrt_sq (norm_nonneg _)] using hl
  have hcancel : Real.exp (C*t) * expWeight t = 1 := by
    change Real.exp (C*t) * Real.exp (-(C*t)) = 1
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  simpa only [← mul_assoc,hcancel,one_mul,hI] using
    mul_le_mul_of_nonneg_left hl' (Real.exp_pos (C*t)).le

end ChaplyginBlowup
