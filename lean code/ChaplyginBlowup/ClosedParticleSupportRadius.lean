import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.AcousticWeightedForces
import Mathlib.Analysis.Calculus.MeanValue

/-! The physical support radius is read from the supremum of the
actual initialized forward particle map on its closed time slab. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The supremum uses all labels and every time in the prescribed closed slab. -/
def closedFlowJacobianSup (T : ℝ) (Φ : ℝ → Space ≃ₜ Space) : ℝ :=
  sSup (Set.range fun a : Icc (0:ℝ) T × Space =>
    ‖velocityJacobian (fun w : SpaceTime => Φ w.1 w.2) (a.1,a.2)‖)

set_option maxHeartbeats 6500000 in
theorem closed_particle_support_radius {T P ℓ : ℝ} (hT : 0 ≤ T)
    (Φ : ℝ → Space ≃ₜ Space) (init : ∀ a, Φ 0 a = a)
    (regular : ContDiffOn ℝ ∞ (fun w : SpaceTime => Φ w.1 w.2) (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (fixes : ∀ t ∈ Icc (0:ℝ) T, Φ t 0 = 0)
    (J : ∀ (t : Icc (0:ℝ) T) a, ‖velocityJacobian (fun w : SpaceTime => Φ w.1 w.2) (t,a)‖ ≤ P) :
    let K := closedFlowJacobianSup T Φ
    1 ≤ K ∧ K ≤ P ∧
    ∀ t ∈ Icc (0:ℝ) T,
      MapsTo (Φ t) (Metric.closedBall (0:Space) (ℓ/2)) (Metric.closedBall (0:Space) ((ℓ/2)*K)) := by
  intro K
  let j (a : Icc (0:ℝ) T × Space) := ‖velocityJacobian (fun w : SpaceTime => Φ w.1 w.2) (a.1,a.2)‖
  let I := Set.range j
  let base : Set.Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have cap : ∀ y ∈ I, y ≤ P := by
    intro y hy
    obtain ⟨a,eq⟩ := hy
    rw [← eq]
    exact J a.1 a.2
  have hbdd : BddAbove I := ⟨P,cap⟩
  have hnon : I.Nonempty := ⟨j (base,0),mem_range_self _⟩
  have hval (t : Icc (0:ℝ) T) (a : Space) : j (t,a) ≤ K :=
    le_csSup hbdd (mem_range_self _)
  have hId : j (base,0) = 1 := by
    change ‖fderiv ℝ (fun a : Space => Φ 0 a) 0‖ = 1
    rw [show (fun a : Space => Φ 0 a) = id from funext init,fderiv_id]
    exact ContinuousLinearMap.norm_id
  have one : 1 ≤ K := hId ▸ hval base 0
  refine ⟨one,csSup_le hnon cap,?_⟩
  intro t ht
  let p : Space → Space := Φ t
  have smooth : ContDiff ℝ ∞ p := contDiffOn_univ.mp
    (regular.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun a _ => ⟨ht,mem_univ a⟩))
  intro a ha
  have diff := (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => smooth.differentiable (by simp) x) (fun x _ => hval ⟨t,ht⟩ x) (mem_univ 0) (mem_univ a)
  change ‖Φ t a-Φ t 0‖ ≤ K*‖a-0‖ at diff
  rw [fixes t ht,sub_zero,sub_zero] at diff
  have hnorm : ‖a‖ ≤ ℓ/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using ha
  rw [Metric.mem_closedBall,dist_zero_right]
  exact diff.trans ((mul_le_mul_of_nonneg_left hnorm (zero_le_one.trans one)).trans_eq (mul_comm _ _))

end ChaplyginBlowup.Seed
