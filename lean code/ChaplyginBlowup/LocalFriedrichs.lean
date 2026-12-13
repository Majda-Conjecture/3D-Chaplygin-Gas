import ChaplyginBlowup.FriedrichsLimit
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A local commutator estimate on a ball requires only C¹ coefficients and an L² field on a slightly larger open ball. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
namespace ChaplyginBlowup.Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem mollify_eq_of_agree {u v : SpaceTime → E} {n : ℕ} {z : SpaceTime}
    (h : ∀ w, ‖z-w‖ ≤ smoothingRadius n → u w = v w) :
    mollify (smoothingKernel n) u z = mollify (smoothingKernel n) v z := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  change smoothingKernel n (z-w) • u w = smoothingKernel n (z-w) • v w
  by_cases hn : smoothingKernel n (z-w) = 0
  · simp [hn]
  · have hs : z-w ∈ tsupport (smoothingKernel n) := subset_closure hn
    rw [(smoothingKernel_properties n).2.2.2.2,mem_closedBall,dist_zero_right] at hs
    rw [h w hs]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem local_mollification_models {a : SpaceTime → E →L[ℝ] F} {u : SpaceTime → E}
    {o : SpaceTime} {R S : ℝ} (hR : 0 ≤ R) (hRS : R < S)
    (ha : ContDiffOn ℝ 1 a (ball o S)) (hu : MemLp u 2 (volume.restrict (ball o S))) :
    ∃ (b : SpaceTime → E →L[ℝ] F) (v : SpaceTime → E) (V : Set SpaceTime),
      IsOpen V ∧ closedBall o R ⊆ V ∧ ContDiff ℝ 1 b ∧ HasCompactSupport b ∧ MemLp v 2 volume ∧
      ∀ᶠ n : ℕ in atTop, EqOn (mollificationError (smoothingKernel n) a u)
        (mollificationError (smoothingKernel n) b v) V := by
  let δ := (S-R)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hS : R+3*δ < S := by dsimp [δ]; linarith
  let φ : ContDiffBump o := ⟨R+2*δ,R+3*δ,by positivity,by linarith⟩
  let b := fun w => φ w • a w
  let v := (ball o S).indicator u
  have hv : MemLp v 2 volume := (memLp_indicator_iff_restrict measurableSet_ball).2 hu
  have hK : HasCompactSupport b := φ.hasCompactSupport.smul_right (f' := a)
  have hb : ContDiff ℝ 1 b := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases h : z ∈ tsupport (φ : SpaceTime → ℝ)
    · rw [φ.tsupport_eq,mem_closedBall] at h
      have hz : z ∈ ball o S := h.trans_lt hS
      exact φ.contDiff.contDiffAt.smul (ha.contDiffAt (isOpen_ball.mem_nhds hz))
    · apply (contDiffAt_const (c := (0 : E →L[ℝ] F))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (φ : SpaceTime → ℝ)).isOpen_compl.mem_nhds h] with w hw
      change φ w • a w = 0
      rw [image_eq_zero_of_notMem_tsupport hw,zero_smul]
  have agree {w : SpaceTime} (hw : dist w o ≤ R+2*δ) : a w = b w ∧ u w = v w := by
    have hone : φ w = 1 := φ.one_of_mem_closedBall hw
    have hs : w ∈ ball o S := lt_of_le_of_lt hw (by linarith)
    exact ⟨by simp [b,hone],(Set.indicator_of_mem hs u).symm⟩
  have eqOn {n : ℕ} (hn : smoothingRadius n < δ) {z : SpaceTime} (hz : z ∈ ball o (R+δ)) :
      mollificationError (smoothingKernel n) a u z = mollificationError (smoothingKernel n) b v z := by
    have hz' : dist z o < R+δ := hz
    have land (w : SpaceTime) (hw : ‖z-w‖ ≤ smoothingRadius n) : dist w o ≤ R+2*δ := by
      have hd : dist w z ≤ smoothingRadius n := by rwa [dist_comm,dist_eq_norm_sub]
      have htri := dist_triangle w z o
      linarith
    have eu := mollify_eq_of_agree (fun w hw => (agree (land w hw)).2)
    have eprod : mollify (smoothingKernel n) (fun w => a w (u w)) z =
        mollify (smoothingKernel n) (fun w => b w (v w)) z := by
      apply mollify_eq_of_agree
      intro w hw
      obtain ⟨ea,ev⟩ := agree (land w hw)
      rw [ea,ev]
    simp only [mollificationError,eprod,eu,(agree (w := z) (by linarith)).1]
  refine ⟨b,v,ball o (R+δ),isOpen_ball,fun z hz => lt_of_le_of_lt (show dist z o ≤ R from hz) (by linarith),hb,hK,hv,?_⟩
  exact ((tendsto_order.mp smoothingRadius_zero).2 δ hδ).mono (fun _ hn _ hz => eqOn hn hz)

omit [CompleteSpace E] [CompleteSpace F] in
/-- On an open neighborhood of the smaller closed ball the regularized error is C¹
for all sufficiently small radii. The neighborhood is independent of the radius. -/
theorem mollificationError_local_C1 {a : SpaceTime → E →L[ℝ] F} {u : SpaceTime → E}
    {o : SpaceTime} {R S : ℝ} (hR : 0 ≤ R) (hRS : R < S)
    (ha : ContDiffOn ℝ 1 a (ball o S)) (hu : MemLp u 2 (volume.restrict (ball o S))) :
    ∃ V : Set SpaceTime, IsOpen V ∧ closedBall o R ⊆ V ∧ ∀ᶠ n : ℕ in atTop,
      ContDiffOn ℝ 1 (mollificationError (smoothingKernel n) a u) V := by
  obtain ⟨b,v,V,hV,hRV,hb,hK,hv,hEq⟩ := local_mollification_models hR hRS ha hu
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuous hb.continuous
  have hav := field_action_memLp hb.continuous hv ((norm_nonneg _).trans (hM o)) hM
  refine ⟨V,hV,hRV,?_⟩
  filter_upwards [hEq] with n h
  have hd := (smoothingKernel_properties n).1
  have hκ := (smoothingKernel_properties n).2.1
  have hc : ContDiff ℝ 1 (mollificationError (smoothingKernel n) b v) :=
    ((smooth_mollify hd hκ (hav.locallyIntegrable (by norm_num))).of_le (by simp)).sub
      (hb.clm_apply ((smooth_mollify hd hκ (hv.locallyIntegrable (by norm_num))).of_le (by simp)))
  exact hc.contDiffOn.congr h

/-- On the inner closed ball all derivatives of order one of the actual error vanish
in L² as the smoothing radius tends to zero. No global extension of the data is assumed. -/
theorem friedrichs_local_l2_zero {a : SpaceTime → E →L[ℝ] F} {u : SpaceTime → E}
    {o : SpaceTime} {R S : ℝ} (hR : 0 ≤ R) (hRS : R < S)
    (ha : ContDiffOn ℝ 1 a (ball o S)) (hu : MemLp u 2 (volume.restrict (ball o S))) (d : SpaceTime) :
    Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (mollificationError (smoothingKernel n) a u) z d) 2
      (volume.restrict (closedBall o R))) atTop (𝓝 0) := by
  obtain ⟨b,v,V,hV,hRV,hb,hK,hv,hEq⟩ := local_mollification_models hR hRS ha hu
  obtain ⟨L,hlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hK hb one_ne_zero
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuous hb.continuous
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM o)
  have lim := friedrichs_l2_zero hb hlip hm hM hv d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hEq] with n hn
  refine le_trans ?_ (eLpNorm_mono_measure (fun z => fderiv ℝ (mollificationError (smoothingKernel n) b v) z d)
    (Measure.restrict_le_self (μ := (volume : Measure SpaceTime)) (s := closedBall o R)))
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime)) measurableSet_closedBall] with z hz
  have near : mollificationError (smoothingKernel n) a u =ᶠ[𝓝 z] mollificationError (smoothingKernel n) b v := by
    filter_upwards [hV.mem_nhds (hRV hz)] with w hw
    exact hn hw
  exact congrArg (fun A : SpaceTime →L[ℝ] F => A d) near.fderiv_eq

end ChaplyginBlowup.Acoustic
