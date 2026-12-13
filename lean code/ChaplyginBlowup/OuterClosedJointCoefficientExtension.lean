import ChaplyginBlowup.CompactSlabPhysicalL2Jets
import ChaplyginBlowup.ClosedSobolevSpaceTimeExtension
import ChaplyginBlowup.ExteriorCutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Extension of smooth closed-slab coefficients by spatial localization. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology BigOperators

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem exists_ball_coefficient_extension {T : ℝ} (hT : 0 < T) {f : SpaceTime → E}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) {R : ℝ} (hR : 0 < R) :
    ∃ g : SpaceTime → E, ContDiff ℝ 2 g ∧
      (∀ t : ℝ, ContDiff ℝ ∞ (fun x : Space => g (t,x))) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Space, ‖x‖ ≤ R → g (t,x) = f (t,x) := by
  let w (z : SpaceTime) := outerCutoff R z.2 • f z
  have hw : ContDiffOn ℝ ∞ w (Icc 0 T ×ˢ univ) :=
    ((outerCutoff_smooth R).comp contDiff_snd).contDiffOn.smul hf
  obtain ⟨U,read,spatial,rate⟩ := Seed.exists_compactSlab_physicalL2Jets hT
    (outerCutoff_compact hR) hw (fun t _ x hx => by
      change outerCutoff R x • f (t,x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx,zero_smul])
  obtain ⟨F,_,_,rep,_,slice,joint⟩ := exists_joint_contDiffTwo_extension_of_sobolevTimePaths hT
    (U 0) (U 1) (U 2) (spatial 0) (spatial 1) (spatial 2) (rate 0) (rate 1)
  refine ⟨fun z => F [] z.1 z.2,joint [],fun t => (slice [] t).1,?_⟩
  intro t ht x hx
  let s : Icc (0:ℝ) T := ⟨t,ht⟩
  have ae : (F [] t : Space → E) =ᵐ[volume] fun y => w (t,y) :=
    ((rep [] s).1).symm.trans (read 0 [] s)
  have hs : ContDiff ℝ ∞ (fun y : Space => w (t,y)) := contDiffOn_univ.mp
    (hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨ht,mem_univ y⟩))
  have eq := congrFun (Measure.eq_of_ae_eq ae (F [] t).continuous hs.continuous) x
  exact eq.trans (by simp only [w,outerCutoff_inner hR hx,one_smul])

/-- A one-sided smooth physical coefficient has a jointly C² representative
on all space-time, smooth on every full spatial slice. -/
theorem exists_joint_contDiffTwo_extension_of_closed_smooth {T : ℝ} (hT : 0 < T)
    {f : SpaceTime → E} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) :
    ∃ g : SpaceTime → E, ContDiff ℝ 2 g ∧
      (∀ t : ℝ, ContDiff ℝ ∞ (fun x : Space => g (t,x))) ∧ EqOn g f (Icc 0 T ×ˢ univ) := by
  classical
  let R (n : ℕ) := (n : ℝ)+1
  have hR (n : ℕ) : 0 < R n := by dsimp only [R]; positivity
  let U (n : ℕ) := {x : Space | ‖x‖ < R n}
  have cover : (univ : Set Space) ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n,show ‖x‖ < (n:ℝ)+1 by linarith⟩
  obtain ⟨ρ,subord⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Space) isClosed_univ
    U (fun _ => isOpen_lt continuous_norm continuous_const) cover
  choose G joint slice read using fun n => exists_ball_coefficient_extension hT hf (hR n)
  let g (z : SpaceTime) := ∑ᶠ n : ℕ, ρ n z.2 • G n z
  refine ⟨g,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    let J := ρ.fintsupport z.2
    have near := (continuous_snd.tendsto z).eventually (ρ.eventually_finsupport_subset z.2)
    have eq : g =ᶠ[𝓝 z] (fun q => ∑ n ∈ J, ρ n q.2 • G n q) := by
      filter_upwards [near] with q hq
      apply finsum_eq_sum_of_support_subset
      intro n hn
      apply hq
      apply (ρ.mem_finsupport q.2).mpr
      exact fun hzero => hn (by simp only [hzero,zero_smul])
    refine (ContDiffAt.sum (fun n _ => ?_)).congr_of_eventuallyEq eq
    exact (((ρ n).contMDiff.contDiff.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)).comp contDiff_snd).contDiffAt.smul
      (joint n).contDiffAt
  · intro t
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact ρ.contDiffAt_finsum (fun n _ => (slice n t).contDiffAt)
  · intro z hz
    change (∑ᶠ n : ℕ, ρ n z.2 • G n z) = f z
    rw [← ρ.sum_finsupport_smul_eq_finsum z.2 (fun n x => G n (z.1,x))]
    have he (n : ℕ) (hn : n ∈ ρ.finsupport z.2) : G n z = f z := by
      have h := subord n (subset_tsupport _ ((ρ.mem_finsupport z.2).mp hn))
      exact read n z.1 hz.1 z.2 (le_of_lt h)
    simp only [Prod.mk.eta]
    calc
      _ = ∑ n ∈ ρ.finsupport z.2, ρ n z.2 • f z :=
        Finset.sum_congr rfl fun n hn => by rw [he n hn]
      _ = f z := by rw [← Finset.sum_smul,ρ.sum_finsupport z.2 (mem_univ _),one_smul]

end ChaplyginBlowup.Acoustic
