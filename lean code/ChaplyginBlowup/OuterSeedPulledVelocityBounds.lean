import ChaplyginBlowup.PreparedPacketPulledProfileVelocity

/-! Pointwise control of the first profile jets and the original flow
Jacobian gives the Lipschitz constants in the extended phase equation. -/

noncomputable section
open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup.Seed
open Acoustic

theorem seedPulledProfileVelocity_lipschitz {X : SpaceTime → Space} {V : ℕ → SoundProfile}
    {t : ℝ} {j : ℕ} {Kx K L M H : ℝ≥0}
    (hX : LipschitzWith Kx (fun x => X (t,x)))
    (hJ : ∀ x, ‖inverseFlowJacobian X (t,x)‖ ≤ K)
    (hL : LipschitzWith L (fun x => inverseFlowJacobian X (t,x)))
    (hV : ∀ q : Space × ℝ, ‖(V j ((t,q.1),q.2)).fst‖ ≤ M)
    (hH : LipschitzWith H (fun q : Space × ℝ => (V j ((t,q.1),q.2)).fst)) :
    LipschitzWith (L*M + K*H*max 1 Kx) (seedPulledProfileVelocity X V j t) := by
  let G (x : Space) := inverseFlowJacobian X (t,x)
  let Z (p : Space × ℝ) : Space × ℝ := (X (t,p.1),p.2)
  let U (p : Space × ℝ) := (V j ((t,p.1),p.2)).fst
  have fstLe (p q : Space × ℝ) : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have sndLe (p q : Space × ℝ) : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  have hZ : LipschitzWith (max 1 Kx) Z := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change max (dist (X (t,p.1)) (X (t,q.1))) (dist p.2 q.2) ≤ ↑(max 1 Kx)*dist p q
    apply max_le
    · refine (hX.dist_le_mul p.1 q.1).trans ?_
      exact mul_le_mul (by exact_mod_cast le_max_right 1 Kx) (fstLe p q) dist_nonneg (by positivity)
    · calc
        _ ≤ dist p q := sndLe p q
        _ ≤ ↑(max 1 Kx)*dist p q :=
          le_mul_of_one_le_left dist_nonneg (by exact_mod_cast le_max_left 1 Kx)
  have hUz := hH.comp hZ
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_mul,add_mul]
  change ‖G p.1 (U (Z p))-G q.1 (U (Z q))‖ ≤ _
  rw [show G p.1 (U (Z p))-G q.1 (U (Z q)) =
    (G p.1-G q.1) (U (Z p))+G q.1 (U (Z p)-U (Z q)) by simp only [sub_apply,map_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := (hL.dist_le_mul p.1 q.1).trans (mul_le_mul_of_nonneg_left (fstLe p q) L.coe_nonneg)
    simp only [dist_eq_norm] at h
    calc
      _ ≤ ‖G p.1-G q.1‖*‖U (Z p)‖ := (G p.1-G q.1).le_opNorm _
      _ ≤ ((L:ℝ)*‖p-q‖)*(M:ℝ) := mul_le_mul h (hV (Z p)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have h := hUz.dist_le_mul p q
    simp only [dist_eq_norm,NNReal.coe_mul] at h
    calc
      _ ≤ ‖G q.1‖*‖U (Z p)-U (Z q)‖ := (G q.1).le_opNorm _
      _ ≤ (K:ℝ)*((H:ℝ)*↑(max 1 Kx)*‖p-q‖) := mul_le_mul (hJ q.1) h (norm_nonneg _) K.coe_nonneg
      _ = _ := by ring

end ChaplyginBlowup.Seed
