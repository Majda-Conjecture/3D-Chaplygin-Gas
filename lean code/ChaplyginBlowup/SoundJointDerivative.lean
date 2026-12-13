import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A time derivative in the sup norm and a genuine spatial derivative
combine to give the space-time derivative, including the time boundary. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology BoundedContinuousFunction

namespace ChaplyginBlowup

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 7200000 in
theorem hasFDerivWithinAt_eval_time_space {I : Set ℝ} {t : ℝ} {x : X}
    {U : ℝ → X →ᵇ E} {A : X →ᵇ E} {B : X →L[ℝ] E}
    (hT : HasDerivWithinAt U A I t)
    (hX : HasFDerivAt (U t : X → E) B x) :
    HasFDerivWithinAt (fun z : ℝ × X => U z.1 z.2)
      ((fst ℝ ℝ X).smulRight (A x)+B.comp (snd ℝ ℝ X)) (I ×ˢ univ) (t,x) := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := ε/3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hT' : ∀ᶠ s in 𝓝[I] t, ‖U s-U t-(s-t) • A‖ ≤ δ*‖s-t‖ := by
    simpa only [toSpanSingleton_apply] using
      (Asymptotics.isLittleO_iff.mp hT.hasFDerivWithinAt.isLittleO) hδ
  have hX' : ∀ᶠ y in 𝓝 x, ‖U t y-U t x-B (y-x)‖ ≤ δ*‖y-x‖ :=
    (Asymptotics.isLittleO_iff.mp hX.isLittleO) hδ
  let S := I ×ˢ (univ : Set X)
  have hFt : Tendsto Prod.fst (𝓝[S] (t,x)) (𝓝[I] t) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.1)
  have hFx : Tendsto Prod.snd (𝓝[S] (t,x)) (𝓝 x) := continuous_snd.continuousWithinAt
  have hA : ∀ᶠ z in 𝓝[S] (t,x), ‖A z.2-A x‖ ≤ δ := by
    have h := (((A.continuous.tendsto x).comp hFx).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ × X => A x) (𝓝[S] (t,x)) (𝓝 (A x)))).norm
    rw [sub_self,norm_zero] at h
    exact ((tendsto_order.mp h).2 δ hδ).mono fun _ h => h.le
  filter_upwards [hFt.eventually hT',hFx.eventually hX',hA] with z htz hxz haz
  have h₁ : ‖U z.1 z.2-U t z.2-(z.1-t) • A z.2‖ ≤ δ*‖z.1-t‖ :=
    (((U z.1-U t-(z.1-t) • A).norm_coe_le_norm z.2)).trans htz
  have h₂ : ‖(z.1-t) • (A z.2-A x)‖ ≤ δ*‖z.1-t‖ := by
    rw [norm_smul,mul_comm δ]
    exact mul_le_mul_of_nonneg_left haz (norm_nonneg _)
  have ht_le : ‖z.1-t‖ ≤ ‖z-(t,x)‖ := norm_fst_le (z-(t,x))
  have hx_le : ‖z.2-x‖ ≤ ‖z-(t,x)‖ := norm_snd_le (z-(t,x))
  have he : U z.1 z.2-U t x-((z.1-t) • A x+B (z.2-x)) =
      (U z.1 z.2-U t z.2-(z.1-t) • A z.2)+(z.1-t) • (A z.2-A x)+
        (U t z.2-U t x-B (z.2-x)) := by rw [smul_sub]; abel
  change ‖U z.1 z.2-U t x-((z.1-t) • A x+B (z.2-x))‖ ≤ _
  rw [he]
  calc
    _ ≤ (δ*‖z.1-t‖+δ*‖z.1-t‖)+δ*‖z.2-x‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) hxz)
    _ ≤ (δ*‖z-(t,x)‖+δ*‖z-(t,x)‖)+δ*‖z-(t,x)‖ := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht_le hδ.le)
        (mul_le_mul_of_nonneg_left ht_le hδ.le)) (mul_le_mul_of_nonneg_left hx_le hδ.le)
    _ = ε*‖z-(t,x)‖ := by dsimp only [δ]; ring

end ChaplyginBlowup
