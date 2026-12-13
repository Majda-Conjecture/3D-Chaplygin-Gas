import ChaplyginBlowup.SoundEulerRepresentation
import ChaplyginBlowup.WithinUniformDerivativeLimit

/-! On an older interval all later exact Euler solutions satisfy the quadratic
sound equation. It gives the missing time derivative of every limiting spatial
jet. Localization in space needs no uniform bound for the layers at infinity. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

private theorem outer_sound_jet_derivative_on_window {T : ℝ} (u : ℕ → Flow) (S : ℕ → ℝ)
    (hLive : ∀ n, T < S n) (hu : ∀ n, SolvesOn (u n) (S n))
    (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hLim : ∀ l : List (Fin 3), TendstoUniformlyOn (fun n (p : SpaceTime) =>
      orderedDerivative (l.map axis) (fun x => flowSoundField (u n) (p.1,x)) p.2)
      (Z l) atTop (Icc 0 T ×ˢ univ)) :
    ∀ l p, p ∈ Icc 0 T ×ˢ (univ : Set Space) → HasFDerivWithinAt (Z l)
      (soundJetDifferential l (fun w => Z w p)) (Icc 0 T ×ˢ univ) p := by
  let W := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let A (n : ℕ) := Ico (0:ℝ) (S n) ×ˢ (univ : Set Space)
  let F n := classicalSoundJet (A n) (flowSoundField (u n))
  have hSub (n : ℕ) : W ⊆ A n :=
    fun p hp => ⟨⟨hp.1.1,hp.1.2.trans_lt (hLive n)⟩,hp.2⟩
  have hF (l : List (Fin 3)) : TendstoUniformlyOn (fun n => F n l) (Z l) atTop W := by
    apply (hLim l).congr (Eventually.of_forall fun n p hp => ?_)
    exact (classicalSoundJet_eq_slice (uniqueDiffOn_Ico 0 (S n))
      (flowSoundField_contDiffOn (hu n)) (hSub n hp).1 p.2 l).symm
  have hd (n : ℕ) (l : List (Fin 3)) (p : SpaceTime) (hp : p ∈ W) :
      HasFDerivWithinAt (F n l) (soundJetDifferential l (fun w => F n w p)) W p :=
    (hasFDerivWithinAt_classicalSoundJet (hu n).positiveTime (flowSoundField_contDiffOn (hu n))
      (flowSoundField_equation (hu n)) l p (hSub n hp)).mono (hSub n)
  have hc (l : List (Fin 3)) : ContinuousOn (Z l) W :=
    (hF l).continuousOn (Eventually.of_forall fun n p hp => (hd n l p hp).continuousWithinAt).frequently
  intro l p hp
  let B := Metric.closedBall p 1
  let K := W ∩ B
  have hK : IsCompact K := (isCompact_closedBall p 1).inter_left (isClosed_Icc.prod isClosed_univ)
  have hConv : Convex ℝ K := ((convex_Icc 0 T).prod convex_univ).inter (convex_closedBall p 1)
  have hBound (w : List (Fin 3)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖Z w x‖ ≤ M := by
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn ((hc w).mono inter_subset_left)
    exact ⟨max 0 M,le_max_left ..,fun x hx => (hM x hx).trans (le_max_right ..)⟩
  have hD := tendstoUniformlyOn_soundJetDifferential F Z
    (fun w => (hF w).mono (show K ⊆ W from inter_subset_left)) hBound l
  apply (hasFDerivWithinAt_inter (Metric.closedBall_mem_nhds p zero_lt_one)).1
  exact hasFDerivWithinAt_of_uniform_derivative_limit hConv hD
    (fun n x hx => (hd n l x hx.1).mono inter_subset_left)
    (fun x hx => (hF l).tendsto_at hx.1) ⟨hp,Metric.mem_closedBall_self zero_le_one⟩

/-- The very same spatial limits are jointly smooth before the terminal
time and satisfy the full sound jet equation, including the initial trace. -/
theorem outer_sound_limit_smooth_of_spatial_jets {T : ℝ} (u : ℕ → Flow) (S τ : ℕ → ℝ)
    (hu : ∀ n, SolvesOn (u n) (S n)) (hLive : ∀ j n, j ≤ n → τ j < S n)
    (hCover : ∀ t ∈ Ico 0 T, ∃ j, t < τ j) (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hLim : ∀ (l : List (Fin 3)) j, TendstoUniformlyOn (fun n (p : SpaceTime) =>
      orderedDerivative (l.map axis) (fun x => flowSoundField (u n) (p.1,x)) p.2)
      (Z l) atTop (Icc 0 (τ j) ×ˢ univ)) :
    let A := Ico (0:ℝ) T ×ˢ (univ : Set Space)
    (∀ l, ContDiffOn ℝ ∞ (Z l) A) ∧
      ∀ l p, p ∈ A → HasFDerivWithinAt (Z l) (soundJetDifferential l (fun w => Z w p)) A p := by
  intro A
  have hDer (l : List (Fin 3)) (p : SpaceTime) (hp : p ∈ A) :
      HasFDerivWithinAt (Z l) (soundJetDifferential l (fun w => Z w p)) A p := by
    obtain ⟨j,hj⟩ := hCover p.1 hp.1
    have hShift (w : List (Fin 3)) := fun v hv =>
      (tendsto_add_atTop_nat j).eventually ((hLim w j) v hv)
    have hLocal := outer_sound_jet_derivative_on_window (fun n => u (n+j)) (fun n => S (n+j))
      (fun n => hLive j _ (Nat.le_add_left j n)) (fun n => hu (n+j)) Z hShift l p
      ⟨⟨hp.1.1,hj.le⟩,hp.2⟩
    apply (hasFDerivWithinAt_congr_set _).mp hLocal
    filter_upwards [(continuous_fst.tendsto p).eventually (Iio_mem_nhds hj),
      (continuous_fst.tendsto p).eventually (Iio_mem_nhds hp.1.2)] with y hy hy'
    apply propext
    change (0 ≤ y.1 ∧ y.1 ≤ τ j) ∧ y.2 ∈ (univ : Set Space) ↔
      (0 ≤ y.1 ∧ y.1 < T) ∧ y.2 ∈ (univ : Set Space)
    simp only [show y.1 ≤ τ j from le_of_lt hy,show y.1 < T from hy',and_true]
  exact ⟨soundPhysical_contDiffOn_of_joint_derivatives Z
    (fun l p hp => (hDer l p hp).continuousWithinAt) hDer,hDer⟩

end ChaplyginBlowup.Acoustic
