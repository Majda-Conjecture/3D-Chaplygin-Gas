import ChaplyginBlowup.PressureHessianSpatialDerivative
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Read the actual velocity and reciprocal density from the same
acoustic state on a spatial slice, including at a closed time face. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem closed_physical_low_spatial_jets {T J : ℝ} {f : Flow}
    (smooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (f.v w.1 w.2,(f.ρ w.1 w.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (t : Icc (0:ℝ) T)
    (cap : ∀ m ≤ 3, ∀ x, ‖iteratedFDeriv ℝ m (fun p => flowSoundField f (t,p)) x‖ ≤ J) :
    let v := f.v t
    let c (x : Space) := (f.ρ t x)⁻¹
    ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ c ∧
      ∀ m ≤ 3, ∀ x, ‖iteratedFDeriv ℝ m v x‖ ≤ J ∧ ‖iteratedFDeriv ℝ m c x‖ ≤ 1+J := by
  intro v c
  let G (x : Space) := flowSoundField f (t,x)
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let g := P ∘ G
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by
    simpa only [P,WithLp.fstL_apply,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) y
  have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun y => by
    simpa only [Q,WithLp.sndL_apply,one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y
  have state : ContDiff ℝ ∞ (fun x => (v x,c x)) := by
    apply contDiffOn_univ.mp
    exact smooth.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      (fun x _ => ⟨t.property,mem_univ x⟩)
  have hG : ContDiff ℝ ∞ G := energyPairMap.contDiff.comp
    ((state.snd.sub contDiff_const).prodMk state.fst)
  have hv : v = Q ∘ G := funext fun x => (flowSoundField_snd f (t,x)).symm
  have hc : c = fun x => 1+g x := funext fun x => (flowSoundField_fst f (t,x)).symm
  have hd : fderiv ℝ c = fderiv ℝ g := by
    rw [hc]
    funext x
    exact fderiv_const_add 1
  refine ⟨state.fst,state.snd,?_⟩
  intro m hm x
  have top : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have vg : ‖iteratedFDeriv ℝ m v x‖ ≤ J := by
    rw [hv]
    exact (Q.norm_iteratedFDeriv_comp_left hG.contDiffAt top).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (cap m hm x))
  have cg : ‖iteratedFDeriv ℝ m g x‖ ≤ J :=
    (P.norm_iteratedFDeriv_comp_left hG.contDiffAt top).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans (cap m hm x))
  refine ⟨vg,?_⟩
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero] at cg ⊢
    rw [hc]
    exact (norm_add_le _ _).trans (by simpa only [norm_one] using add_le_add_right cg 1)
  | succ m =>
    rw [← norm_iteratedFDeriv_fderiv (n := m),hd,norm_iteratedFDeriv_fderiv (n := m)]
    exact cg.trans (le_add_of_nonneg_left zero_le_one)

end ChaplyginBlowup.Seed
