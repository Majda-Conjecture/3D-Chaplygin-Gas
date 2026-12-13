import ChaplyginBlowup.SecondPacketActualSmoothAmplitude
import ChaplyginBlowup.LeadingAmplitudeAnchoredFlow
import ChaplyginBlowup.TimeTraceSlowClockMean

/-! The original second amplitude has one physical transverse trace
on the whole window. Its restricted integral is the same selected
history datum after the exact Mach time change. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Variational

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

private theorem frame_inverse_readout {F : Space →L[ℝ] Space} (unit : IsUnit F)
    (Q : P₂ →ₗᵢ[ℝ] Space) (u : Space) (y : P₂) (read : F (Q y) = u) :
    Q.toContinuousLinearMap.adjoint (Ring.inverse F u) = y := by
  have h := congrArg (fun A : Space →L[ℝ] Space => A (Q y)) (Ring.inverse_mul_cancel F unit)
  change Ring.inverse F (F (Q y)) = Q y at h
  rw [← read,h]
  exact congrArg (fun A : P₂ →L[ℝ] P₂ => A y) Q.adjoint_comp_self

set_option maxRecDepth 14500 in
set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 25500000 in
theorem CenteredPacketProfileParticles.physical_transverse_trace
    {μ z U R Bflow Cnext seedTime absolute budget CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ) :
    let T := child.nextPacketStop
    let L := μ*child.target
    let I := Icc (0:ℝ) T
    let s : I := ⟨child.target,window.1.le,window.2.1.le.trans window.2.2.2.2.1.le⟩
    let Xs := slowParticleMap μ Φ
    let X (p : SpaceTime) := Φ p.1 p.2
    let v := Function.uncurry child.flow.v
    let P := secondPacketLowCoefficientCap μ z Cnext
    let m₀ := particleFlowActivationCovector Xs (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : P₂} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    let Q₀ := fixedTransverseFrame m₀ hn
    ∃ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space))
      (V : Space → Trace T (Space →L[ℝ] Space)) (W : Space → Trace T P₂),
      ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q₁ ∧ ContDiff ℝ ∞ W ∧
      (∀ a, totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W a))) =
        (s:ℝ) • (L⁻¹ • ξ)) ∧
      ∀ a (t : I),
        Q a t = (velocityJacobian X (t,a)).comp Q₀.toContinuousLinearMap ∧
        V a t = velocityJacobian v (flowLift X (t,a)) ∧
        Q₁ a t = (V a t).comp (Q a t) ∧
        HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (Q a)) (Q₁ a t) I (t:ℝ) ∧
        (∀ y, ‖y‖ ≤ P*‖Q a t y‖) ∧ Q a t (W a t) = u a (μ*t) ∧
        HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W a))
          (-(2:ℝ) • ((Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint) (Q₁ a t (W a t))) I (t:ℝ) := by
  intro T L I s Xs X v P m₀ hL hn ξ u hu Q₀
  let slab := I ×ˢ (univ : Set Space)
  let Y (p : SpaceTime) := (Φ p.1).symm p.2
  let b (p : SpaceTime) := (velocityJacobian Y p).adjoint m₀
  let w (a : Space) (t : ℝ) := u a (μ*t)
  let vs (p : SpaceTime) := μ⁻¹ • v (p.1/μ,p.2)
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have hP : 0 < P := by unfold P secondPacketLowCoefficientCap; positivity [inv_pos.mpr hμ]
  have hLast : L ≤ μ*T := mul_le_mul_of_nonneg_left s.property.2 hμ.le
  have coeff := center.ray.low_label_coefficients hμ window
  obtain ⟨smoothU,rate⟩ := center.smooth_second_packet_amplitude hμ window hu
  obtain ⟨_,_,_,_,regular,hX,hY,_,_,_,_action,_,_,oldRates,_,_,_,_⟩ := center.ray
  have hv : ContDiffOn ℝ ∞ v slab := window.2.2.2.2.2.2.2.1.fst
  have time (t : I) : (μ*(t:ℝ))/μ = t := by field_simp [hμ.ne']
  have ts (t : I) : μ*(t:ℝ) ∈ Icc 0 (μ*T) :=
    ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
  have df (t : I) (a : Space) :
      velocityJacobian X (t,a) = velocityJacobian Xs (μ*t,a) := by
    change fderiv ℝ (Φ t : Space → Space) a = fderiv ℝ (Φ ((μ*(t:ℝ))/μ) : Space → Space) a
    rw [time t]
  have inv (t : I) (a : Space) : inverseFlowJacobian X (t,a) = inverseFlowJacobian Xs (μ*t,a) := by
    rw [inverseFlowJacobian,inverseFlowJacobian,df]
  have capInv (a : Space) (_ : a ∈ (univ : Set Space)) (t : ℝ) (ht : t ∈ I) :
      ‖inverseFlowJacobian X (t,a)‖ ≤ P :=
    (congrArg norm (inv ⟨t,ht⟩ a)).trans_le ((coeff (μ*t) (ts ⟨t,ht⟩)).1 a).2.1
  have canonical (a : Space) (_ : a ∈ (univ : Set Space)) (t : ℝ) (ht : t ∈ I) :
      ⟪transportedPhaseCovector X m₀ (t,a),w a t⟫_ℝ = 0 ∧
      HasDerivWithinAt (w a) (amplitudeRhs (velocityJacobian v (flowLift X (t,a)))
        (transportedPhaseCovector X m₀ (t,a)) (w a t)) I t := by
    have normal := (rate a ⟨t,ht⟩).1
    change b (t,X (t,a)) = transportedPhaseCovector Xs m₀ (μ*t,a) at normal
    have eq : b (t,X (t,a)) = transportedPhaseCovector X m₀ (t,a) := by
      rw [normal,transportedPhaseCovector,transportedPhaseCovector,← inv ⟨t,ht⟩ a]
    rw [← eq]
    exact (rate a ⟨t,ht⟩).2
  obtain ⟨Q,Q₁,V,W,hQ,hQ₁,_,_,frame,read⟩ :=
    exists_leadingAmplitude_frameTrace_of_actualFlow (O := univ) hT hP regular hX hv hn Q₀
      (range_fixedTransverseFrame m₀ hn) w capInv canonical
  have slowMap : MapsTo (fun p : SpaceTime => (p.1/μ,p.2)) (Icc (0:ℝ) L ×ˢ (univ : Set Space)) slab := by
    intro p hp
    exact ⟨⟨div_nonneg hp.1.1 hμ.le,(div_le_iff₀ hμ).mpr ((hp.1.2.trans hLast).trans_eq (mul_comm μ T))⟩,mem_univ _⟩
  have clockSmooth : ContDiff ℝ ∞ (fun p : SpaceTime => (p.1/μ,p.2)) :=
    (contDiff_fst.div_const μ).prodMk contDiff_snd
  have slowX : ContDiffOn ℝ ∞ Xs (Icc (0:ℝ) L ×ˢ (univ : Set Space)) := hX.comp clockSmooth.contDiffOn slowMap
  have slowV : ContDiffOn ℝ ∞ vs (Icc (0:ℝ) L ×ˢ (univ : Set Space)) :=
    (contDiffOn_const (c := μ⁻¹)).smul (hv.comp clockSmooth.contDiffOn slowMap)
  obtain ⟨Qs,_Q₁s,_Vs,Ws,_hQs,_,_,mean,readS⟩ :=
    exists_slow_ray_normalized_history_traces hL hLast hP oldRates coeff hn ξ u slowX slowV (fun a => (hu a).2.2)
  have meanW (a : Space) : totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W a))) = (s:ℝ) • (L⁻¹ • ξ) := by
    apply leadingHistory_rescale_prescribedMean window.1 hμ _ (Ws a) ξ _ (mean a)
    intro t
    let t' : I := ⟨t,t.property.1,t.property.2.trans s.property.2⟩
    let τ : Icc (0:ℝ) L := ⟨μ*t,mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
    change W a t' = Ws a τ
    have eq := (read a (mem_univ a) t').2.1
    change W a t' = Q₀.toContinuousLinearMap.adjoint (inverseFlowJacobian X (t',a) (w a t')) at eq
    rw [eq,inv t' a]
    have h := (readS a τ).2.2.2.2.2.1
    rw [(readS a τ).1] at h
    exact frame_inverse_readout (oldRates.1.jacobian_isUnit τ a) Q₀ _ _ h
  have hLift : ContDiffOn ℝ ∞ (flowLift X) slab := contDiffOn_fst.prodMk hX
  have hMap : MapsTo (flowLift X) slab slab := fun _ hp => ⟨hp.1,mem_univ _⟩
  have smoothInv : ContDiffOn ℝ ∞ (inverseFlowJacobian X) slab := by
    refine (((profile_timeJet_spatialSliceDerivative hT isOpen_univ hY 0).1).comp hLift hMap).congr ?_
    intro p hp
    exact inverseFlowJacobian_eq_fderiv_symm Φ p.1 p.2
      ((contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨hp.1,mem_univ x⟩))).differentiable (by simp))
      ((contDiffOn_univ.mp (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨hp.1,mem_univ x⟩))).differentiable (by simp))
  let f (p : SpaceTime) := Q₀.toContinuousLinearMap.adjoint (inverseFlowJacobian X p (w p.2 p.1))
  have hf : ContDiffOn ℝ ∞ f slab :=
    Q₀.toContinuousLinearMap.adjoint.contDiff.comp_contDiffOn (smoothInv.clm_apply smoothU)
  obtain ⟨W',hs,readW⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ f hf
  have smoothW : ContDiff ℝ ∞ W := contDiffOn_univ.mp (hs.congr (fun a aU => by
    apply ContinuousMap.ext
    intro t
    exact ((read a aU t).2.1).trans (readW a aU t).symm))
  exact ⟨Q,Q₁,V,W,hQ,hQ₁,smoothW,meanW,fun a t =>
    ⟨(frame a t).1,(frame a t).2.1,(frame a t).2.2.1,(frame a t).2.2.2,
      (read a (mem_univ a) t).1,(read a (mem_univ a) t).2.2⟩⟩

abbrev FirstChildSecondCenterData.physical_transverse_trace
    {μ z U R Bflow Cnext seedTime absolute budget ζ CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ) :=
  @CenteredPacketProfileParticles.physical_transverse_trace μ z U R Bflow Cnext seedTime absolute budget CH child Φ hμ window center.profile_particles

end ChaplyginBlowup.Seed
