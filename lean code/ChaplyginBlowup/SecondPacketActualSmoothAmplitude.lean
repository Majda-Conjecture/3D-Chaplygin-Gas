import ChaplyginBlowup.FirstChildSecondAmplitudeLabelBounds
import ChaplyginBlowup.FirstChildSecondMaterialPhase
import ChaplyginBlowup.SlowRaySmoothHistoryTrace
import ChaplyginBlowup.RayClosedAmplitudeJointReadout
import ChaplyginBlowup.OuterSeedFirstRayAmplitude

/-! Smoothness of the original normalized second amplitude is obtained
from its own fixed-endpoint history and carried through the whole actual
physical window by its original homogeneous equation. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

set_option maxRecDepth 15500 in
set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 22500000 in
theorem CenteredPacketProfileParticles.smooth_second_packet_amplitude
    {μ z U R Bflow Cnext seedTime absolute budget CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let L := μ*child.target
    let Xs := slowParticleMap μ Φ
    let m₀ := particleFlowActivationCovector Xs (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let X (w : SpaceTime) := Φ w.1 w.2
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let b (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    let w (a : Space) (t : ℝ) := u a (μ*t)
    ContDiffOn ℝ ∞ (fun p : SpaceTime => w p.2 p.1) slab ∧
      ∀ a (t : I), b (t,X (t,a)) = transportedPhaseCovector Xs m₀ (μ*t,a) ∧
        ⟪b (t,X (t,a)),w a t⟫_ℝ = 0 ∧
        HasDerivWithinAt (w a)
          (amplitudeRhs (velocityJacobian (Function.uncurry child.flow.v) (t,X (t,a))) (b (t,X (t,a))) (w a t)) I t := by
  intro T I slab L Xs m₀ X Y b hL hn ξ u hu w
  let v := Function.uncurry child.flow.v
  let vs (p : SpaceTime) : Space := μ⁻¹ • v (p.1/μ,p.2)
  let P := secondPacketLowCoefficientCap μ z Cnext
  let M (p : SpaceTime) := velocityJacobian v (flowLift X p)
  let n := b ∘ flowLift X
  have Tpos : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have Llast : L ≤ μ*T := mul_le_mul_of_nonneg_left (window.2.1.le.trans window.2.2.2.2.1.le) hμ.le
  have hp : 0 < P := by unfold P secondPacketLowCoefficientCap; positivity [inv_pos.mpr hμ]
  have coeff := center.ray.low_label_coefficients hμ window
  have hV : ContDiffOn ℝ ∞ v slab := window.2.2.2.2.2.2.2.1.fst
  obtain ⟨_hφ,hb,_material,hbnz,phase⟩ := center.actual_material_phase hμ window
  obtain ⟨_,_,_,_,_regular,hX,_,_,_,_,action,_,_,rates,_,_,_,_⟩ := center.ray
  let rs (p : SpaceTime) : SpaceTime := (p.1/μ,p.2)
  have hrs : ContDiff ℝ ∞ rs := (contDiff_fst.div_const μ).prodMk contDiff_snd
  have hMap : MapsTo rs (Icc 0 L ×ˢ (univ : Set Space)) slab := by
    intro p h
    refine ⟨⟨div_nonneg h.1.1 hμ.le,?_⟩,mem_univ _⟩
    exact (div_le_iff₀ hμ).mpr ((h.1.2.trans Llast).trans_eq (mul_comm μ T))
  have hXs : ContDiffOn ℝ ∞ Xs (Icc 0 L ×ˢ (univ : Set Space)) :=
    hX.comp hrs.contDiffOn hMap
  have hvs : ContDiffOn ℝ ∞ vs (Icc 0 L ×ˢ (univ : Set Space)) :=
    (contDiffOn_const (c := μ⁻¹)).smul (hV.comp hrs.contDiffOn hMap)
  obtain ⟨Q,_,W,hQ,_,hW,_,read⟩ := exists_slow_ray_smooth_history_trace hL Llast hp rates action
    coeff hn ξ u hXs hvs (fun a => (hu a).2.2)
  let base := leftEndpoint hL.le
  have initRead : (fun a => w a 0) = fun a => Q a base (W a base) := by
    funext a
    change u a (μ*0) = Q a base (W a base)
    rw [mul_zero]
    exact ((read a base).2.2.2.2.1).symm
  have initial : ContDiff ℝ ∞ (fun a => w a 0) := by
    rw [initRead]
    exact (((ContinuousMap.evalCLM ℝ base).contDiff.comp hQ).clm_apply
      ((ContinuousMap.evalCLM ℝ base).contDiff.comp hW))
  have hFlowLift : ContDiffOn ℝ ∞ (flowLift X) slab := contDiff_fst.contDiffOn.prodMk hX
  have hFlowMap : MapsTo (flowLift X) slab slab := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hM : ContDiffOn ℝ ∞ M slab :=
    ((profile_timeJet_spatialSliceDerivative Tpos isOpen_univ hV 0).1).comp hFlowLift hFlowMap
  have hNormal : ContDiffOn ℝ ∞ n slab := hb.comp hFlowLift hFlowMap
  have nPos (p : SpaceTime) (hp : p ∈ slab) : n p ≠ 0 := hbnz _ (hFlowMap hp)
  have relations (a : Space) (t : I) :
      n (t,a) = transportedPhaseCovector Xs m₀ (μ*t,a) ∧
      ⟪n (t,a),w a t⟫_ℝ = 0 ∧
      HasDerivWithinAt (w a) (amplitudeRhs (M (t,a)) (n (t,a)) (w a t)) I t := by
    have ts : μ*(t:ℝ) ∈ Icc 0 (μ*T) :=
      ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
    have normal : n (t,a) = transportedPhaseCovector Xs m₀ (μ*t,a) := (phase t a).2.2.2
    have sameM : μ • slowParticleVelocityGradient μ child.flow Φ (μ*t,a) = M (t,a) := by
      rw [slowParticleVelocityGradient_eq_scaled,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
      rw [show μ*(t:ℝ)/μ = t by field_simp [hμ.ne']]
      rfl
    have ownRate := ((hu a).1 (μ*t) ts).2.2.1
    have dtime : HasDerivAt (fun s : ℝ => μ*s) μ (t:ℝ) := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (t:ℝ)).const_mul μ
    have d := ownRate.scomp (t:ℝ) dtime
    refine ⟨normal,by rw [normal]; exact ((hu a).1 (μ*t) ts).2.2.2,?_⟩
    rw [← amplitudeRhs_scale_matrix,sameM] at d
    change HasDerivAt (w a) (amplitudeRhs (M (t,a))
      (transportedPhaseCovector Xs m₀ (μ*t,a)) (w a t)) (t:ℝ) at d
    rw [← normal] at d
    exact d.hasDerivWithinAt
  exact ⟨closed_amplitude_contDiffOn_of_initial_label Tpos M n w hM hNormal nPos initial
    (fun a t => (relations a t).2.2),relations⟩

abbrev FirstChildSecondCenterData.smooth_second_packet_amplitude
    {μ z U R Bflow Cnext seedTime absolute budget ζ CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ) :=
  @CenteredPacketProfileParticles.smooth_second_packet_amplitude μ z U R Bflow Cnext seedTime absolute budget CH child Φ hμ window center.profile_particles

end ChaplyginBlowup.Seed
