import ChaplyginBlowup.OuterClosedCoefficientReflection
import ChaplyginBlowup.OuterReflectedCoefficientBounds
import ChaplyginBlowup.SoundWeightedQuadratic

/-! Choose the physical sound and velocity on the same open time collar.
Only the sound is clamped a second time to preserve its positive lower
bound and normalized density contrast at all extended times. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff BoundedContinuousFunction ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- Representatives used for the physical coefficients of the finite-order
linear inverse. Their closed-slab equality includes both time faces. -/
structure ClosedSoundVelocityRepresentatives {T : ℝ} (hT : 0 < T) (m : ℝ)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) where
  η : ℝ
  C : SpaceTime → ℝ
  V : SpaceTime → Space
  hη : 0 < η
  leQuarter : η ≤ T/4
  velocity_eq : V = closedTimeReflection hT v
  sound_clamp : ∀ z, C z = closedTimeReflection hT c
    (projIcc (-η) (T+η) (by linarith [hη]) z.1,z.2)
  sound_eq : EqOn C c (Icc 0 T ×ˢ univ)
  velocity_agree : EqOn V v (Icc 0 T ×ˢ univ)
  sound_cont : Continuous C
  velocity_cont : Continuous V
  sound_joint : ContDiffOn ℝ 2 C (Ioo (-η) (T+η) ×ˢ univ)
  velocity_joint : ContDiffOn ℝ 2 V (Ioo (-η) (T+η) ×ˢ univ)
  sound_closed : ContDiffOn ℝ ∞ C (Icc 0 T ×ˢ univ)
  velocity_closed : ContDiffOn ℝ ∞ V (Icc 0 T ×ˢ univ)
  sound_slice : ∀ t : ℝ, ContDiff ℝ ∞ (fun x : Space => C (t,x))
  velocity_slice : ∀ t : ℝ, ContDiff ℝ ∞ (fun x : Space => V (t,x))
  caps : ∃ Mv Kv Mc Kc : ℝ≥0, ∀ t x,
    ‖V (t,x)‖ ≤ Mv ∧ ‖fderiv ℝ (fun y => V (t,y)) x‖ ≤ Kv ∧
    |C (t,x)| ≤ Mc ∧ ‖fderiv ℝ (fun y => C (t,y)) x‖ ≤ Kc
  lower : ∀ z, m/2 ≤ C z
  density : ∀ t x, |relativeDensity (fun y => (C (t,y))⁻¹) x| ≤ annularDensityThreshold

private theorem exists_trace_value_cap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {f : Icc (0:ℝ) T → Space → F}
    (word : HasContinuousBoundedSpatialDerivativesTo 0 f) :
    ∃ M : ℝ≥0, ∀ t x, ‖f t x‖ ≤ M := by
  obtain ⟨G,cG,rep⟩ := word [] le_rfl
  obtain ⟨P,cap⟩ := isCompact_univ.exists_bound_of_continuousOn cG.continuousOn
  refine ⟨‖P‖₊,fun t x => ?_⟩
  have eq : G t x = f t x := rep t x
  rw [← eq]
  exact ((G t).norm_coe_le_norm x).trans ((cap t (mem_univ t)).trans (Real.le_norm_self P))

/-- Three finite spatial weak derivatives of the joint physical background
supply all uniform spatial value and first derivative bounds. -/
theorem exists_closed_sound_velocity_representatives {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ univ)) (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ univ))
    (Bg : List Space → Trace T EnergySpace)
    (weak : ∀ t, HasSpatialWeakDerivativesTo 3 (fun l => Bg l t))
    (rep : ∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (lower : ∀ t ∈ Icc 0 T, ∀ x, m ≤ c (t,x))
    {B : ℝ → ℝ} (hB : Measurable B) (posB : ∀ r > 0, 0 ≤ B r)
    (rad : ∀ t ∈ Ioo 0 T, ∀ x : Space, 0 < ‖x‖ → ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖)
    (small : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≤ ENNReal.ofReal (annularDensityThreshold*m/4)) :
    Nonempty (ClosedSoundVelocityRepresentatives hT m c v) := by
  let I := Icc (0:ℝ) T
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SpaceTime → F}
      (s : ContDiffOn ℝ ∞ f (I ×ˢ univ)) (t : I) : ContDiff ℝ ∞ (fun x : Space => f (t,x)) :=
    contDiffOn_univ.mp (s.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  let sound (t : I) (x : Space) := c (t,x)
  let vel (t : I) (x : Space) := v (t,x)
  let bg (t : I) (x : Space) := energyPairMap (sound t x-1,vel t x)
  have sc (t : I) : ContDiff ℝ ∞ (sound t) := slice hc t
  have sv (t : I) : ContDiff ℝ ∞ (vel t) := slice hv t
  have sb (t : I) : ContDiff ℝ ∞ (bg t) :=
    energyPairMap.contDiff.comp (((sc t).sub contDiff_const).prodMk (sv t))
  have w := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := 1) le_rfl Bg bg sb weak rep
  have cw : HasContinuousBoundedSpatialDerivativesTo 1 sound := by
    have h := w.map (WithLp.fstL 2 ℝ ℝ Space) sb
    change HasContinuousBoundedSpatialDerivativesTo 1 (fun t x => sound t x-1) at h
    simpa only [sub_add_cancel] using h.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (sc t).sub contDiff_const) (fun _ => contDiff_const)
  have vw : HasContinuousBoundedSpatialDerivativesTo 1 vel := w.map (WithLp.sndL 2 ℝ ℝ Space) sb
  have cw₀ : HasContinuousBoundedSpatialDerivativesTo 0 sound := fun l hl => cw l (by omega)
  have vw₀ : HasContinuousBoundedSpatialDerivativesTo 0 vel := fun l hl => vw l (by omega)
  obtain ⟨Mc,bMc⟩ := exists_trace_value_cap cw₀
  obtain ⟨Mv,bMv⟩ := exists_trace_value_cap vw₀
  obtain ⟨Kc,bKc⟩ := exists_trace_value_cap (cw.fderiv sc)
  obtain ⟨Kv,bKv⟩ := exists_trace_value_cap (vw.fderiv sv)
  obtain ⟨η,hη,leQuarter,density⟩ := exists_closedTimeReflection_density_collar_of_radial hT hm cw₀
    (fun t ht => (sc ⟨t,Ioo_subset_Icc_self ht⟩).of_le (by decide)) lower hB posB rad small
  let J := Icc (-η) (T+η)
  have ends : -η ≤ T+η := by linarith
  let τ (t : ℝ) : J := projIcc (-η) (T+η) ends t
  let C (z : SpaceTime) := closedTimeReflection hT c (τ z.1,z.2)
  let V := closedTimeReflection hT v
  have fix (z : SpaceTime) (ht : z.1 ∈ J) : C z = closedTimeReflection hT c z := by
    change closedTimeReflection hT c (projIcc (-η) (T+η) ends z.1,z.2) = _
    rw [projIcc_of_mem ends ht]
  have cEq : EqOn C c (I ×ˢ univ) := by
    intro z hz
    exact (fix z ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩).trans (closedTimeReflection_eqOn hT c hz)
  have vEq : EqOn V v (I ×ˢ univ) := closedTimeReflection_eqOn hT v
  have inc : Ioo (-η) (T+η) ×ˢ (univ : Set Space) ⊆ Ioo (-(T/4)) (T+T/4) ×ˢ univ := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,mem_univ _⟩
  refine ⟨{
    η := η
    C := C
    V := V
    hη := hη
    leQuarter := leQuarter
    velocity_eq := rfl
    sound_clamp := fun _ => rfl
    sound_eq := cEq
    velocity_agree := vEq
    sound_cont := (continuous_closedTimeReflection hT hc.continuousOn).comp
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
    velocity_cont := continuous_closedTimeReflection hT hv.continuousOn
    sound_joint := ((contDiffOn_closedTimeReflection hT hc).mono inc).congr
      (fun z hz => fix z (Ioo_subset_Icc_self hz.1))
    velocity_joint := (contDiffOn_closedTimeReflection hT hv).mono inc
    sound_closed := hc.congr cEq
    velocity_closed := hv.congr vEq
    sound_slice := fun t => closedTimeReflection_spatial_smooth hT (fun q hq => sc ⟨q,hq⟩) (τ t)
    velocity_slice := fun t => closedTimeReflection_spatial_smooth hT (fun q hq => sv ⟨q,hq⟩) t
    caps := ?_
    lower := fun z => (density _ (τ z.1).property).1 z.2
    density := fun t x => (density _ (τ t).property).2 x }⟩
  refine ⟨7*Mv,7*Kv,7*Mc,7*Kc,fun t x => ?_⟩
  have vCap := closedTimeReflection_spatial_caps hT
    (fun q hq => (sv ⟨q,hq⟩).differentiable (by simp))
    (fun q hq y => ⟨bMv ⟨q,hq⟩ y,bKv ⟨q,hq⟩ y⟩) t x
  have cCap := closedTimeReflection_spatial_caps hT
    (fun q hq => (sc ⟨q,hq⟩).differentiable (by simp))
    (fun q hq y => ⟨bMc ⟨q,hq⟩ y,bKc ⟨q,hq⟩ y⟩) (τ t) x
  exact ⟨vCap.1,vCap.2,cCap.1,cCap.2⟩

end ChaplyginBlowup.Acoustic
