import ChaplyginBlowup.AcousticTimeSlab
import ChaplyginBlowup.AcousticSourceWork
import ChaplyginBlowup.AcousticEnergyControl

/-! Identify the homogeneous Sobolev potential of a smooth solution and estimate the local energy norm and the traces at both time endpoints. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic
open Helmholtz ChaplyginBlowup.Dyadic

private theorem test_sections (φ : ScalarTest) :
    ∃ g : gradientSpace (volume : Measure Space), (gradient φ =ᵐ[volume] g.val) ∧
      ((φ : Space → ℝ) =ᵐ[volume] potentialOf g) := by
  have hg : testGradient volume φ ∈ gradientSpace (volume : Measure Space) := by
    apply (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨φ,φ.contDiff,φ.hasCompactSupport,testGradient_ae volume φ⟩
  let g : gradientSpace (volume : Measure Space) := ⟨testGradient volume φ,hg⟩
  have H : (testValue φ,g.val) ∈ homogeneousSpace volume :=
    (testValue.prod (testGradient volume)).range.le_topologicalClosure ⟨φ,rfl⟩
  have he : testValue φ = potentialOf g :=
    (unique_potential volume 1 (by simp) g.property).unique H (potentialOf_mem g)
  refine ⟨g,(testGradient_ae volume φ).symm,?_⟩
  rw [← he]
  exact (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport : MemLp φ 6 volume).coeFn_toLp.symm

/-- The actual mollified pressure and potential have the canonical
gradient relation even with only continuity of the joint time trace. -/
theorem Variables.sobolev_ofFields_of_spatially_smooth_potential {τ : Measure ℝ}
    {p ψ : SpaceTime → ℝ}
    (hp : AEStronglyMeasurable p (τ.prod volume)) (hψ : AEStronglyMeasurable ψ (τ.prod volume))
    (hq : AEStronglyMeasurable (fun z : SpaceTime => gradient (fun x => ψ (z.1,x)) z.2) (τ.prod volume))
    (h : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => ψ (t,x)) ∧ HasCompactSupport (fun x => ψ (t,x))) :
    (Variables.ofFields p ψ).Sobolev τ := by
  refine ⟨hp,hq,hψ,?_⟩
  filter_upwards [h] with t ht
  let φ : ScalarTest := ⟨fun x => ψ (t,x),ht.1,ht.2,fun _ _ => trivial⟩
  exact test_sections φ

theorem Variables.sobolev_ofFields (τ : Measure ℝ) {p ψ : SpaceTime → ℝ}
    (mp : AEStronglyMeasurable p (τ.prod volume)) (hψ : ContDiff ℝ ∞ ψ)
    (hK : ∀ᵐ t ∂τ, HasCompactSupport (fun x => ψ (t,x))) : (ofFields p ψ).Sobolev τ := by
  have hq : (ofFields p ψ).q = spatialGradient ψ :=
    funext (fun z => (spatialGradient_slice (hψ.differentiable (by simp) z)).symm)
  have hQ : AEStronglyMeasurable (ofFields p ψ).q (τ.prod volume) :=
    hq ▸ (smooth_spatialGradient hψ).continuous.aestronglyMeasurable
  exact Variables.sobolev_ofFields_of_spatially_smooth_potential mp hψ.continuous.aestronglyMeasurable hQ
    (hK.mono fun t ht => ⟨hψ.comp (contDiff_const.prodMk contDiff_id),ht⟩)

def kineticL2 (p ψ : SpaceTime → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => (Variables.ofFields p ψ).kinetic (t,x)) 2 volume

theorem kineticL2_squared (p ψ : SpaceTime → ℝ) (t : ℝ) :
    (kineticL2 p ψ t)^2 = ∫⁻ x, ENNReal.ofReal ((p (t,x))^2+‖gradient (fun y => ψ (t,y)) x‖^2) := by
  rw [kineticL2,l2_square_integral]
  apply lintegral_congr
  intro x
  rw [Real.enorm_of_nonneg (show 0 ≤ (Variables.ofFields p ψ).kinetic (t,x) from Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (show 0 ≤ (Variables.ofFields p ψ).kinetic (t,x) from Real.sqrt_nonneg _) 2]
  exact congrArg ENNReal.ofReal (Real.sq_sqrt (x := (p (t,x))^2+‖gradient (fun y => ψ (t,y)) x‖^2) (by positivity))

/-- The radial momentum endpoint needs only the actual spatial slice
of the pressure and of the canonical compact potential. -/
theorem radialMomentum_endpoint_of_spatial {p ψ : SpaceTime → ℝ} (t : ℝ)
    (hpC : Continuous (fun x => p (t,x))) (hP : HasCompactSupport (fun x => p (t,x)))
    (hψ : ContDiff ℝ ∞ (fun x => ψ (t,x))) (hΨ : HasCompactSupport (fun x => ψ (t,x)))
    {R : ℝ} (hR : 0 < R) :
    ‖∫ x, radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x)‖ₑ ≤ 3*(kineticL2 p ψ t)^2 := by
  let φ : ScalarTest := ⟨fun x => ψ (t,x),hψ,hΨ,fun _ _ => trivial⟩
  obtain ⟨g,hq,hpot⟩ := test_sections φ
  have hp : MemLp (fun x => p (t,x)) 2 volume := hpC.memLp_of_hasCompactSupport hP
  let P := hp.toLp _
  have hrep : (P : Space → ℝ) =ᵐ[volume] fun x => p (t,x) := hp.coeFn_toLp
  have heq : (∫ x, radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x)) =
      ∫ x, P x*momentumFactor R g x := by
    apply integral_congr_ae
    filter_upwards [hq,hpot,hrep] with x hqx hφx hpx
    have hg : gradient (fun y => ψ (t,y)) x = g.val x := hqx
    have hφ : ψ (t,x) = potentialOf g x := hφx
    rw [hpx]
    simp only [dilation,momentumFactor,radialMultiplier,real_inner_smul_left,hg,hφ]
    ring
  have hG : ‖g.val‖ₑ ≤ kineticL2 p ψ t := by
    rw [Lp.enorm_def,← eLpNorm_congr_ae hq]
    exact eLpNorm_mono_ae_real (Eventually.of_forall fun x => (Variables.ofFields p ψ).q_le_kinetic (t,x))
  have hP₂ : ‖P‖ₑ ≤ kineticL2 p ψ t := by
    rw [Lp.enorm_def,eLpNorm_congr_ae hrep]
    apply eLpNorm_mono_ae_real (Eventually.of_forall (fun x => ?_))
    change ‖p (t,x)‖ ≤ Real.sqrt _
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [heq]
  refine (momentum_bound hR g P).2.trans ?_
  exact (mul_le_mul' hP₂ (mul_le_mul_right hG 3)).trans_eq (by ring)

variable {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space}

theorem CompactAcousticOn.momentum_endpoint (h : CompactAcousticOn I c p ψ f G v) (t : ℝ)
    {R : ℝ} (hR : 0 < R) : ‖radialMomentum R p ψ t‖ₑ ≤ 3*(kineticL2 p ψ t)^2 := by
  obtain ⟨K,hK,hs⟩ := h.support
  have hP : HasCompactSupport (fun x => p (t,x)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (fun _ hx => hs t (.inl hx))
  have hΨ : HasCompactSupport (fun x => ψ (t,x)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (fun _ hx => hs t (.inr hx))
  have heq : radialMomentum R p ψ t =
      ∫ x, radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x) := by
    unfold radialMomentum
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change radialWeight R x*(p (t,x)*spaceDilation ψ (t,x)) =
      radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x)
    rw [spaceDilation_slice (h.potential.differentiable (by simp) (t,x))]
  rw [heq]
  exact radialMomentum_endpoint_of_spatial t
    (h.pressure.continuous.comp (continuous_const.prodMk continuous_id)) hP
    (h.potential.comp (contDiff_const.prodMk contDiff_id)) hΨ hR

theorem integrated_energy_constants {cMin cMax ν : ℝ} (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax)
    (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
      ∀ {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space},
        CompactAcousticOn I c p ψ f G v → ∀ t : ℝ, (∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
        ENNReal.ofReal k*(kineticL2 p ψ t)^2 ≤ ENNReal.ofReal (totalEnergy c p ψ v t) ∧
        ENNReal.ofReal (totalEnergy c p ψ v t) ≤ ENNReal.ofReal K*(kineticL2 p ψ t)^2 := by
  obtain ⟨k,K,hk,hK,point⟩ := uniform_energy h₀ h₁ hν hsub
  refine ⟨k,K,hk,hK,?_⟩
  intro I c p ψ f G v H t bounds
  obtain ⟨S,hS,hs⟩ := H.support
  have hE := smooth_energyDensity H.sound H.nonzero H.pressure H.potential H.velocity
  have hcpt : HasCompactSupport (fun x => energyDensity c p ψ v (t,x)) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (energyDensity_support H.potential c v hs t) hS.isClosed)
  have hi : Integrable (fun x => energyDensity c p ψ v (t,x)) volume :=
    (hE.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hcpt
  let P (x : Space) := (p (t,x))^2 + ‖gradient (fun y => ψ (t,y)) x‖^2
  have hh (x : Space) : k*P x ≤ energyDensity c p ψ v (t,x) ∧ energyDensity c p ψ v (t,x) ≤ K*P x := by
    have hx := bounds x
    have he := point (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) hx.1 hx.2.1 hx.2.2
    simpa only [P,energyDensity,spatialGradient_slice (H.potential.differentiable (by simp) (t,x)),add_comm] using he
  have hnn : ∀ᵐ x ∂volume, 0 ≤ energyDensity c p ψ v (t,x) := Eventually.of_forall (fun x =>
    (mul_nonneg hk.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hh x).1)
  rw [totalEnergy,ofReal_integral_eq_lintegral_ofReal hi hnn,kineticL2_squared,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ⟨lintegral_mono (fun x => by simpa only [ENNReal.ofReal_mul hk.le] using ENNReal.ofReal_le_ofReal (hh x).1),
    lintegral_mono (fun x => by simpa only [ENNReal.ofReal_mul hK.le] using ENNReal.ofReal_le_ofReal (hh x).2)⟩

/-- No finiteness of the unknown local energy is needed as an independent assumption
when the smooth estimates are absorbed on a compact time interval. -/
theorem CompactAcousticOn.finite_localEnergy (h : CompactAcousticOn I c p ψ f G v) (a b : ℝ) :
    localEnergy (volume.restrict (Icc a b)) (Variables.ofFields p ψ).size < ⊤ := by
  obtain ⟨K,hK,hs⟩ := h.support
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0:Space)).mp hK.isBounded
  let L := max 1 r
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let A (z : SpaceTime) := |p z|+‖spatialGradient ψ z‖+|ψ z|
  have hA : Continuous A := (h.pressure.continuous.abs.add (smooth_spatialGradient h.potential).continuous.norm).add h.potential.continuous.abs
  obtain ⟨m,hm⟩ := (isCompact_Icc (a := a) (b := b)).prod hK |>.exists_bound_of_continuousOn hA.continuousOn
  let M := max 0 m
  have zero {s : ℝ} {x : Space} (hx : x ∉ K) : p (s,x) = 0 ∧ (Variables.ofFields p ψ).q (s,x) = 0 ∧ ψ (s,x) = 0 := by
    obtain ⟨hz,hq⟩ := compact_fields_zero h.potential hs s hx
    exact ⟨hz,(spatialGradient_slice (h.potential.differentiable (by simp) (s,x))).symm.trans hq,
      Function.notMem_support.mp (fun hw => hx (hs s (.inr (subset_tsupport _ hw))))⟩
  let : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  apply localEnergy_finite_of_bounded_support (volume.restrict (Icc a b)) _ hL (show 0 ≤ M from le_max_left ..)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with t ht
    intro x
    by_cases hx : x ∈ K
    · have bound := (hm (t,x) ⟨ht,hx⟩).trans (le_max_right 0 m)
      rw [Real.norm_of_nonneg (show 0 ≤ A (t,x) from add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _))] at bound
      dsimp only [A] at bound
      rw [spatialGradient_slice (h.potential.differentiable (by simp) (t,x))] at bound
      change |p (t,x)| ≤ M ∧ ‖gradient (fun y => ψ (t,y)) x‖ ≤ M ∧ |ψ (t,x)| ≤ M
      constructor
      · linarith [norm_nonneg (gradient (fun y => ψ (t,y)) x),abs_nonneg (ψ (t,x))]
      constructor <;> linarith [abs_nonneg (p (t,x)),abs_nonneg (ψ (t,x)),norm_nonneg (gradient (fun y => ψ (t,y)) x)]
    · obtain ⟨hz,hq,hw⟩ := zero (s := t) hx
      change |p (t,x)| ≤ M ∧ ‖(Variables.ofFields p ψ).q (t,x)‖ ≤ M ∧ |ψ (t,x)| ≤ M
      simp [hz,hq,hw,M]
  · apply Eventually.of_forall
    intro t x hx
    apply zero
    intro hmem
    have small := hr hmem
    rw [Metric.mem_ball,dist_zero_right] at small
    exact (not_lt.mpr (le_max_right 1 r)) (hx.trans small)

end ChaplyginBlowup.Acoustic
