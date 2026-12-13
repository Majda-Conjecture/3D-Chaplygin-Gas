import ChaplyginBlowup.AcousticFluxLimit
import ChaplyginBlowup.DyadicSmoothingGeometry

/-! For a fixed spatial cutoff, the flux commutators tend to zero in the ordinary source norm on the whole space. -/
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

theorem mollify_zero_outside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpaceTime → E} {R : ℝ} {n : ℕ} (hn : smoothingRadius n ≤ 1)
    (hu : ∀ z, R < ‖z.2‖ → u z = 0) {z : SpaceTime} (hz : R + 1 < ‖z.2‖) :
    mollify (smoothingKernel n) u z = 0 := by
  change (∫ w, smoothingKernel n (z - w) • u w) = 0
  apply integral_eq_zero_of_ae
  filter_upwards with w
  by_cases hk : smoothingKernel n (z - w) = 0
  · simp [hk]
  · have hdist : ‖z.2 - w.2‖ ≤ smoothingRadius n :=
      (norm_snd_le (z - w)).trans (smoothingKernel_displacement hk)
    have htri : ‖z.2‖ ≤ ‖z.2 - w.2‖ + ‖w.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z.2 - w.2) w.2
    simp [hu w (by linarith)]

private theorem error_zero_outside {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : SpaceTime → E} {R : ℝ} {n : ℕ} (hn : smoothingRadius n < 1)
    (hu : ∀ z, R < ‖z.2‖ → u z = 0) (a : SpaceTime → E →L[ℝ] F)
    {z : SpaceTime} (hz : R + 1 < ‖z.2‖) :
    mollificationError (smoothingKernel n) a u z = 0 := by
  have ha : ∀ w, R < ‖w.2‖ → a w (u w) = 0 := fun w hw => by rw [hu w hw, map_zero]
  simp [mollificationError, mollify_zero_outside hn.le hu hz, mollify_zero_outside hn.le ha hz]

private theorem ordinary_zero_of_restrict {E : Type*} [NormedAddCommGroup E]
    {a b L : ℝ} (hI : Icc a b ⊆ closedBall 0 L) {F : ℕ → SpaceTime → E}
    (hlim : Tendsto (fun n => ∫⁻ t, eLpNorm (fun x => F n (t,x)) 2
      (volume.restrict (closedBall 0 L)) ∂volume.restrict (closedBall 0 L)) atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, ∀ z : SpaceTime, L < ‖z.2‖ → F n z = 0) :
    Tendsto (fun n => ordinaryNorm (volume.restrict (Icc a b)) (F n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hF] with n hn
  have he (t : ℝ) : eLpNorm (fun x => F n (t,x)) 2 volume =
      eLpNorm (fun x => F n (t,x)) 2 (volume.restrict (closedBall 0 L)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall]
    congr 1
    funext x
    by_cases hx : x ∈ closedBall (0 : Space) L
    · rw [indicator_of_mem hx]
    · have hx' : L < ‖x‖ := by
        simpa only [mem_closedBall, dist_zero_right, not_le] using hx
      rw [indicator_of_notMem hx, hn (t,x) hx']
  unfold ordinaryNorm
  simp_rw [he]
  exact lintegral_mono' (Measure.restrict_mono hI le_rfl) le_rfl

/-- For an energy field with fixed compact spatial support, the spatial derivatives of both flux commutators tend to zero in L¹ₜL²ₓ on every finite time interval.
Only C¹ regularity of the background on a bounded spacetime neighborhood is needed. -/
theorem acoustic_flux_errors_spatialCut_l1l2_zero (U : Variables ℝ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {a b R L : ℝ}
    (hL : 0 ≤ L) (hcut : R + 1 ≤ L) (hI : Icc a b ⊆ closedBall 0 L)
    (hc : ContDiffOn ℝ 1 c (ball ((0 : ℝ), (0 : Space)) (L + 1)))
    (hnc : ∀ z ∈ ball ((0 : ℝ), (0 : Space)) (L + 1), c z ≠ 0)
    (hv : ContDiffOn ℝ 1 v (ball ((0 : ℝ), (0 : Space)) (L + 1)))
    (hU : MemLp (fun z => (U.p z, U.q z)) 2
      (volume.restrict (ball ((0 : ℝ), (0 : Space)) (L + 1))))
    (hsupport : ∀ z : SpaceTime, R < ‖z.2‖ → (U.p z, U.q z) = 0) :
    let W := fun z => (U.p z, U.q z)
    let Dv := fun n => mollificationError (smoothingKernel n) (fun z => vectorFluxMap (c z) (v z)) W
    let Ds := fun n => mollificationError (smoothingKernel n) (fun z => scalarFluxMap (c z) (v z)) W
    let τ := (volume : Measure ℝ).restrict (Icc a b)
    Tendsto (fun n => ordinaryNorm τ (fun z => divergence (fun y => Dv n (z.1,y)) z.2)) atTop (𝓝 0) ∧
      Tendsto (fun n => ordinaryNorm τ (spatialGradient (Ds n))) atTop (𝓝 0) := by
  let W := fun z => (U.p z, U.q z)
  let Av := fun z => vectorFluxMap (c z) (v z)
  let As := fun z => scalarFluxMap (c z) (v z)
  let Dv := fun n => mollificationError (smoothingKernel n) Av W
  let Ds := fun n => mollificationError (smoothingKernel n) As W
  let P := fun n (z : SpaceTime) => divergence (fun y => Dv n (z.1,y)) z.2
  let Q := fun n => spatialGradient (Ds n)
  have hsmall := (tendsto_order.mp smoothingRadius_zero).2 1 zero_lt_one
  have hs (n : ℕ) (hn : smoothingRadius n < 1) (z : SpaceTime) (hz : L < ‖z.2‖) :
      P n z = 0 ∧ Q n z = 0 := by
    have hz' := hcut.trans_lt hz
    have hvNear : (fun x => Dv n (z.1,x)) =ᶠ[𝓝 z.2] (fun _ => (0 : Space)) := by
      have h := continuousAt_const.eventually_lt continuous_norm.continuousAt hz'
      exact h.mono fun x hx => error_zero_outside hn hsupport Av (z := (z.1,x)) hx
    have hsNear : Ds n =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      have h := continuousAt_const.eventually_lt continuous_snd.norm.continuousAt hz'
      exact h.mono fun w hw => error_zero_outside hn hsupport As hw
    constructor
    · simp [P, divergence, hvNear.fderiv_eq]
    · simp [Q, spatialGradient, hsNear.fderiv_eq]
  obtain ⟨hp,hq⟩ := acoustic_flux_errors_local_l1l2_zero U (t₀ := 0) (x₀ := 0)
    hL (lt_add_of_pos_right _ zero_lt_one) hc hnc hv hU
  exact ⟨ordinary_zero_of_restrict hI (F := P) hp
    (hsmall.mono fun n hn z hz => (hs n hn z hz).1),
    ordinary_zero_of_restrict hI (F := Q) hq
    (hsmall.mono fun n hn z hz => (hs n hn z hz).2)⟩

end ChaplyginBlowup.Acoustic
