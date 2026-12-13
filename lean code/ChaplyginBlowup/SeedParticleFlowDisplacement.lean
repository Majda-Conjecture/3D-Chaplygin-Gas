import ChaplyginBlowup.RayForcedTransverseEulerian
import Mathlib.Analysis.Calculus.MeanValue

/-! Control the spatial support of the transported seed profiles with
the actual particle trajectories. The radius grows by the integral
of the speed bound over the time difference. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Ray

open Acoustic

theorem particleFlow_displacement_le {T B : ℝ} {v X : SpaceTime → Space}
    (hFlow : ∀ t ∈ Icc 0 T, ∀ a,
      HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) (Icc 0 T) t)
    (hVel : ∀ t ∈ Icc 0 T, ∀ x, ‖v (t,x)‖ ≤ B)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (a : Space) :
    ‖X (t,a)-X (s,a)‖ ≤ B * |t-s| := by
  have hOrdered (r q : ℝ) (hr : r ∈ Icc 0 T) (hq : q ∈ Icc 0 T) (hrq : r ≤ q) :
      ‖X (q,a)-X (r,a)‖ ≤ B*(q-r) := by
    have hSub : Icc r q ⊆ Icc 0 T := Icc_subset_Icc hr.1 hq.2
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hFlow u (hSub hu) a).mono hSub)
      (fun u hu => hVel u (hSub (Ico_subset_Icc_self hu)) _) q ⟨hrq,le_rfl⟩
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hOrdered s t hs ht h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,norm_sub_rev]
    exact hOrdered t s ht hs h

theorem particleFlow_image_uniformBall {T B R : ℝ} (hB : 0 ≤ B)
    {v X Y : SpaceTime → Space}
    (hFlow : ∀ t ∈ Icc 0 T, ∀ a,
      HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) (Icc 0 T) t)
    (hVel : ∀ t ∈ Icc 0 T, ∀ x, ‖v (t,x)‖ ≤ B)
    (hInverse : ∀ t x, X (t,Y (t,x)) = x)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    {x : Space} (hx : ‖x‖ ≤ R) :
    ‖X (t,Y (s,x))‖ ≤ R+B*T := by
  have hDifference := particleFlow_displacement_le hFlow hVel hs ht (Y (s,x))
  rw [hInverse] at hDifference
  have hTime : |t-s| ≤ T := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [ht.2,hs.1]⟩
  calc
    _ = ‖(X (t,Y (s,x))-x)+x‖ := by rw [sub_add_cancel]
    _ ≤ ‖X (t,Y (s,x))-x‖+‖x‖ := norm_add_le _ _
    _ ≤ B*T+R := add_le_add (hDifference.trans (mul_le_mul_of_nonneg_left hTime hB)) hx
    _ = _ := add_comm _ _

end ChaplyginBlowup.Ray
