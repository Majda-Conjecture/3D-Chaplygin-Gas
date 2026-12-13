import ChaplyginBlowup.SpaceTimeApproximation
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Spacetime mollification converges strongly to the identity in L². -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E]

theorem translation_l2_zero {u : SpaceTime → E} (hu : MemLp u 2 volume) :
    Tendsto (fun y : SpaceTime => eLpNorm (fun x => u (x-y)-u x) 2 volume) (𝓝 0) (𝓝 0) := by
  let U := hu.toLp u
  let g : C(SpaceTime,C(SpaceTime,SpaceTime)) :=
    (ContinuousMap.mk (fun p : SpaceTime × SpaceTime => p.2-p.1) (continuous_snd.sub continuous_fst)).curry
  have mp (y : SpaceTime) : MeasurePreserving (g y) volume volume := measurePreserving_sub_right volume y
  let τ (y : SpaceTime) := Lp.compMeasurePreserving (g y) (mp y) U
  have hτ : Continuous τ := (show Continuous (fun _ : SpaceTime => U) from continuous_const).compMeasurePreservingLp
    g.continuous mp (by norm_num)
  have hzero : τ 0 = U := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving U (mp 0)] with x hx
    change (τ 0) x = U (x-0) at hx
    simpa only [sub_zero] using hx
  have hU : (U : SpaceTime → E) =ᵐ[volume] u := hu.coeFn_toLp
  have hnorm (y : SpaceTime) : eLpNorm (fun x => u (x-y)-u x) 2 volume = ‖τ y-U‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [hU,(mp y).quasiMeasurePreserving.ae hU,Lp.coeFn_compMeasurePreserving U (mp y),
      Lp.coeFn_sub (τ y) U] with x hx hy hs hd
    change u (x-y)-u x = (τ y-U) x
    change (τ y) x = U (x-y) at hs
    change U (x-y) = u (x-y) at hy
    calc
      _ = (τ y) x-U x := by rw [hs,hy,hx]
      _ = _ := hd.symm
  simp_rw [hnorm]
  have hc : Continuous (fun y : SpaceTime => ‖τ y - U‖ₑ) := (show Continuous (fun y : SpaceTime => τ y-U) from hτ.sub continuous_const).enorm
  simpa only [hzero,sub_self,enorm_zero] using hc.tendsto (0 : SpaceTime)

variable [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem mollify_congr_ae (κ : SpaceTime → ℝ) {u v : SpaceTime → E} (h : u =ᵐ[volume] v) :
    mollify κ u = mollify κ v := by
  funext x
  apply integral_congr_ae
  exact h.mono fun y hy => congrArg (fun e : E => κ (x-y) • e) hy

/-- Strong convergence for every physical L² representative. The time variable
is mollified together with the three spatial coordinates. -/
theorem mollify_l2_zero {u : SpaceTime → E} (hu : MemLp u 2 volume) :
    Tendsto (fun n => eLpNorm (fun x => mollify (smoothingKernel n) u x-u x) 2 volume) atTop (𝓝 0) := by
  let v := hu.1.mk u
  have he : u =ᵐ[volume] v := hu.1.ae_eq_mk
  have hv : MemLp v 2 volume := (memLp_congr_ae he).mp hu
  have eqn (n : ℕ) : eLpNorm (fun x => mollify (smoothingKernel n) u x-u x) 2 volume =
      eLpNorm (fun x => mollify (smoothingKernel n) v x-v x) 2 volume := by
    rw [mollify_congr_ae (smoothingKernel n) he]
    exact eLpNorm_congr_ae (he.mono fun x hx => congrArg (fun e => mollify (smoothingKernel n) v x-e) hx)
  simp_rw [eqn]
  apply tendsto_order.2
  refine ⟨fun k hk => (not_lt_of_ge (bot_le : (0:ℝ≥0∞) ≤ k) hk).elim,?_⟩
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have near := (tendsto_order.mp (translation_l2_zero hv)).2 a ha
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [(tendsto_order.mp smoothingRadius_zero).2 R hR] with n hn
  apply lt_of_le_of_lt _ hab
  apply mollify_l2_error_le (smoothingBump n) hu.1.stronglyMeasurable_mk (hv.locallyIntegrable (by norm_num))
  intro y hy
  exact (hBall (show y ∈ ball (0:SpaceTime) R by simpa only [mem_ball,dist_zero_right] using lt_trans hy hn)).le

end ChaplyginBlowup.Acoustic
