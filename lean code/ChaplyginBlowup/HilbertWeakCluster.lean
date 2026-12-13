import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Bounded approximate solutions have an actual weak Hilbert-space limit
along a filter refining the original sequence. -/

noncomputable section

open Set Filter Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- No sequential compactness assumption on the Hilbert space is needed.
The refining filter is shared by all weak tests. -/
theorem exists_hilbertWeakCluster (u : ℕ → H) {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (l : Filter ℕ) (v : H), l.NeBot ∧ l ≤ atTop ∧ ‖v‖ ≤ M ∧
      ∀ φ : H, Tendsto (fun n => ⟪u n,φ⟫) l (𝓝 ⟪v,φ⟫) := by
  let D := toDual ℝ H
  let S : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) M
  let f (n : ℕ) : WeakDual ℝ H := (D (u n)).toWeakDual
  have hf (n : ℕ) : f n ∈ S := by
    change D (u n) ∈ closedBall 0 M
    rw [mem_closedBall,dist_zero_right,D.norm_map]
    exact hM n
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hS : IsCompact S := WeakDual.isCompact_closedBall _ _
  obtain ⟨g,hg,hlim⟩ := hS.ultrafilter_le_nhds (L.map f) (by
    rw [le_principal_iff]
    change ∀ᶠ n in (L : Filter ℕ), f n ∈ S
    exact Eventually.of_forall hf)
  let v := D.symm g.toStrongDual
  have hv : D v = g.toStrongDual := D.apply_symm_apply _
  have hvM : ‖v‖ ≤ M := by
    change g.toStrongDual ∈ closedBall (0 : StrongDual ℝ H) M at hg
    rwa [← hv,mem_closedBall,dist_zero_right,D.norm_map] at hg
  refine ⟨L,v,inferInstance,Ultrafilter.of_le _,hvM,?_⟩
  intro φ
  have he : Continuous (fun g : WeakDual ℝ H => g φ) := WeakDual.eval_continuous φ
  have hh : Tendsto f (L : Filter ℕ) (𝓝 g) := hlim
  have ht := (he.tendsto g).comp hh
  change Tendsto (fun n => (D (u n)) φ) (L : Filter ℕ) (𝓝 (g.toStrongDual φ)) at ht
  simpa only [← hv,D,toDual_apply_apply] using ht

omit [CompleteSpace H] in
theorem tendsto_inner_of_weak_strong {ι : Type*} {l : Filter ι}
    {u w : ι → H} {v φ : H} {M : ℝ} (hU : ∀ i, ‖u i‖ ≤ M)
    (hWeak : ∀ y : H, Tendsto (fun i => ⟪u i,y⟫) l (𝓝 ⟪v,y⟫))
    (hStrong : Tendsto w l (𝓝 φ)) :
    Tendsto (fun i => ⟪u i,w i⟫) l (𝓝 ⟪v,φ⟫) := by
  have he : Tendsto (fun i => ⟪u i,w i - φ⟫) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => M * ‖w i - φ‖)
    · filter_upwards with i
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hU i) (norm_nonneg _))
    · simpa only [sub_self,norm_zero,mul_zero] using (hStrong.sub (tendsto_const_nhds (x := φ))).norm.const_mul M
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using he.add (hWeak φ)

end ChaplyginBlowup
