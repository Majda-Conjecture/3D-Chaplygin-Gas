import ChaplyginBlowup.OuterSeedActualFirstRay
import ChaplyginBlowup.ClosedSlabFlowPhysicalTime
import ChaplyginBlowup.OuterLocalizedClosedParticleFlow
import ChaplyginBlowup.ClosedSlabMaterialPhase
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! The original physical clock for the first exact seed ray, with both
particle maps smooth up to the time faces of the first packet. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev

/-- The physical particle flow and the geometric comparison act on the
same labels. The two time variables meet at the actual packet endpoints. -/
structure FirstOuterRayPhysicalFlow (μ S ℓ K : ℝ) (v : SpaceTime → Space) where
  time_pos : 0 < S/μ
  maps : ℝ → Space ≃ₜ Space
  initial : ∀ x, maps 0 x = x
  regular : ClosedSlabFlowRegularity (S/μ) (fun z => maps z.1 z.2) v
  smooth_velocity : ContDiffOn ℝ ∞ v (Icc 0 (S/μ) ×ˢ (univ : Set Space))
  smooth_forward : ContDiffOn ℝ ∞ (fun z : SpaceTime => maps z.1 z.2)
    (Icc 0 (S/μ) ×ˢ (univ : Set Space))
  smooth_inverse : ContDiffOn ℝ ∞ (fun z : SpaceTime => (maps z.1).symm z.2)
    (Icc 0 (S/μ) ×ˢ (univ : Set Space))
  distortion : ∀ (t : Icc (0:ℝ) (S/μ)) x,
    let X (z : SpaceTime) := maps z.1 z.2
    ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K
  data : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)
  geometry : ∃ F F₁ Z Z₁, PhysicalGeometryConclusion data F F₁ Z Z₁
  center : (data.center : Space) = 0
  center_fixed : ∀ (t : Icc (0:ℝ) (S/μ)), maps t 0 = 0
  amplitude_initial : ∀ ξ, data.w ξ 0 = axis 1
  amplitude_radius : data.δ = ℓ
  height_pos : 0 < data.hchild
  start : data.t₀ = 0
  window : data.S = Icc 0 S
  horizon : data.time data.H = S
  gradient : ∀ (t : Icc (0:ℝ) (S/μ)) (ξ : Metric.closedBall (0:Space) ℓ),
    velocityJacobian v (t,maps t ξ) = μ • data.M ξ (μ*t)
  phaseNormal : ∀ (t : Icc (0:ℝ) (S/μ)) (ξ : Metric.closedBall (0:Space) ℓ),
    data.r ξ (μ*t) = transportedPhaseCovector (fun z => maps z.1 z.2)
      (EulerPacketCrossProduct.cross (axis 0) (axis 1)) (t,ξ)
  coupling_near_one : |data.nextCoupling-1| ≤ 22*data.σ^4

set_option maxHeartbeats 17000000 in
theorem FirstOuterRayOnExactSeed.exists_physical_flow_with_geometry_and_frame_data
    {μ X Rm L Cflow Gbase : ℝ} (hμ : 0 < μ)
    {old : ExactOuterLayer μ (X^(1/4:ℝ)) 0} (ray : FirstOuterRayOnExactSeed μ X Rm L Cflow Gbase old) :
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let ℓ := Real.exp (-8*z)
    let G := 1+(1+Rm)*Real.log (X^L)
    0 < S → S/μ < old.target+6*outerSlowWidth z 0/μ →
    ∃ physical : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun z => old.flow.v z.1 z.2),
      physical.data.targetTime = outerSlowWidth z 0 ∧ physical.data.hchild = outerShearSize z 1 ∧
      physical.data.Θ ≤ 4*X^2 ∧ physical.data.ε = (X^500)⁻¹ ∧
      physical.data.σ = Real.sqrt ((X^2)⁻¹) ∧ physical.data.a = 1 ∧
      |physical.data.nextCoupling/physical.data.a-1| ≤ 22*(X^4)⁻¹ ∧
      physical.data.nextTilt*X^2 ∈ Icc (1/2) 2 := by
  intro z S ℓ G hS hLife
  let T := S/μ
  let I := Icc (0:ℝ) T
  let J := Icc (0:ℝ) S
  let slab := I ×ˢ (univ : Set Space)
  let v (q : SpaceTime) := old.flow.v q.1 q.2
  let w (q : SpaceTime) := μ⁻¹ • v (q.1/μ,q.2)
  have hT : 0 < T := div_pos hS hμ
  have hScale : μ*T = S := by dsimp only [T]; field_simp
  have hMap (t : I) : μ*(t:ℝ) ∈ J := ⟨mul_nonneg hμ.le t.property.1,
    (mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans_eq hScale⟩
  rcases ray with ⟨_,Φ,A,P,hP,hEq,hField,hAt,hInit,hReg,hCaps,
    D,hCenter,hM,hm,hU₀,hStart,hWindow,hTarget,hEnd,hδ,hHeight,hσ,hε,_,hΘ,ha,_,_,hCoupling,hTilt,hGeometry⟩
  let Ψ (t : ℝ) := Φ (μ*t)
  let Xs (q : SpaceTime) := Φ q.1 q.2
  let Xp (q : SpaceTime) := Ψ q.1 q.2
  have hInit' (x : Space) : Ψ 0 x = x := by simpa only [Ψ,mul_zero] using hInit x
  have physical := ClosedSlabFlowRegularity.to_physical_time (v := v) hμ hReg
  have hFlow : ClosedSlabFlowRegularity T Xp v := physical.1
  have hv : ContDiffOn ℝ ∞ v slab :=
    old.solves.smoothV.mono (fun q hq => ⟨⟨hq.1.1,hq.1.2.trans_lt hLife⟩,hq.2⟩)
  have hFieldPhys (t : I) : (fun x => v (t,x)) =
      μ • (A.field ⟨μ*t,hMap t⟩ : Space → Space) := by
    funext x
    change v (t,x) = μ • A.field ⟨μ*t,hMap t⟩ x
    rw [hField]
    change v (t,x) = μ • (μ⁻¹ • v (μ*(t:ℝ)/μ,x))
    rw [show μ*(t:ℝ)/μ = t by field_simp]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  let speed : ℝ≥0 := ⟨μ*‖A.field‖,mul_nonneg hμ.le (norm_nonneg _)⟩
  let jacobian : ℝ≥0 := ⟨μ*‖A.derivative.field‖,mul_nonneg hμ.le (norm_nonneg _)⟩
  have hSpeed (t : ℝ) (ht : t ∈ I) (x : Space) : ‖v (t,x)‖ ≤ (speed:ℝ) := by
    let s : J := ⟨μ*t,hMap ⟨t,ht⟩⟩
    rw [congrFun (hFieldPhys ⟨t,ht⟩) x]
    change ‖μ • A.field s x‖ ≤ μ*‖A.field‖
    rw [norm_smul,Real.norm_of_nonneg hμ.le]
    exact mul_le_mul_of_nonneg_left (((A.field s).norm_coe_le_norm x).trans
      (A.field.norm_coe_le_norm s)) hμ.le
  have hJac (t : ℝ) (ht : t ∈ I) (x : Space) : ‖velocityJacobian v (t,x)‖ ≤ (jacobian:ℝ) := by
    let s : J := ⟨μ*t,hMap ⟨t,ht⟩⟩
    change ‖fderiv ℝ (fun x => v (t,x)) x‖ ≤ μ*‖A.derivative.field‖
    rw [hFieldPhys ⟨t,ht⟩,fderiv_const_smul_field]
    change ‖μ • fderiv ℝ (A.field s : Space → Space) x‖ ≤ _
    rw [← A.derivativeField_eq]
    refine (opNorm_smul_le μ (A.derivativeField s x)).trans ?_
    rw [Real.norm_of_nonneg hμ.le]
    exact mul_le_mul_of_nonneg_left (((A.derivative.field s).norm_coe_le_norm x).trans
      (A.derivative.field.norm_coe_le_norm s)) hμ.le
  obtain ⟨Φ',_,_,hX,hY,_,_,_,unique⟩ :=
    exists_smooth_closed_particle_flow_of_velocity hT v speed jacobian hv hSpeed hJac
  have hSame : EqOn Ψ Φ' I := unique Ψ hInit' (fun t ht x => hFlow.path_rate ⟨t,ht⟩ x)
  have hX' : ContDiffOn ℝ ∞ Xp slab := hX.congr (fun q hq =>
    congrArg (fun f : Space ≃ₜ Space => f q.2) (hSame hq.1))
  have hY' : ContDiffOn ℝ ∞ (fun q : SpaceTime => (Ψ q.1).symm q.2) slab :=
    hY.congr (fun q hq => congrArg (fun f : Space ≃ₜ Space => f.symm q.2) (hSame hq.1))
  have hCenterFixed (t : I) : Ψ t 0 = 0 := by
    have hLip (s : ℝ) (hs : s ∈ I) : LipschitzWith jacobian (fun x => v (s,x)) := by
      have hSmooth : ContDiff ℝ ∞ (fun x => v (s,x)) :=
        contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun _ _ => ⟨hs,mem_univ _⟩))
      exact lipschitzWith_of_nnnorm_fderiv_le (hSmooth.differentiable (by simp))
        (fun x => NNReal.coe_le_coe.mp (hJac s hs x))
    have hZero (s : ℝ) (hs : s ∈ I) : v (s,0) = 0 := by
      have hOdd := old.odd s ⟨hs.1,hs.2.trans_lt hLife⟩ (0:Space)
      rw [neg_zero] at hOdd
      change v (s,0) = -v (s,0) at hOdd
      have hAdd := add_eq_zero_iff_eq_neg.mpr hOdd
      rw [← two_smul ℝ] at hAdd
      exact (smul_eq_zero.mp hAdd).resolve_left (by norm_num)
    have hConst (s : ℝ) (hs : s ∈ I) :
        HasDerivWithinAt (fun _ : ℝ => (0:Space)) (v (s,0)) I s := by
      rw [hZero s hs]
      exact hasDerivWithinAt_const s I (0:Space)
    exact eqOn_closedParticlePaths_of_same_velocity v hLip (hInit' 0)
      (fun s hs => hFlow.path_rate ⟨s,hs⟩ 0) hConst t.property
  have sigmaFourth : D.σ^4 = (X^4)⁻¹ := calc
    _ = (D.σ^2)^2 := by ring
    _ = ((X^2)⁻¹)^2 := by rw [hσ,Real.sq_sqrt (inv_nonneg.mpr (sq_nonneg X))]
    _ = _ := by rw [inv_pow,← pow_mul]
  have couplingNearOne : |D.nextCoupling-1| ≤ 22*D.σ^4 := by
    rw [sigmaFourth]
    simpa only [ha,div_one] using hCoupling
  refine ⟨{ time_pos := hT, maps := Ψ, initial := hInit', regular := hFlow
            smooth_velocity := hv, smooth_forward := hX', smooth_inverse := hY'
            data := D, geometry := hGeometry, center := hCenter, center_fixed := hCenterFixed
            amplitude_initial := hU₀
            amplitude_radius := hδ, height_pos := hHeight.symm ▸ Real.exp_pos _
            start := hStart, window := hWindow, horizon := hEnd
            coupling_near_one := couplingNearOne
            distortion := ?_, gradient := ?_, phaseNormal := ?_ },hTarget,hHeight,hΘ,hε,hσ,ha,hCoupling,hTilt⟩
  · intro t x
    have hf := (physical.2 t x).1
    change velocityJacobian Xp (t,x) = velocityJacobian Xs (μ*t,x) at hf
    have hb : inverseFlowJacobian Xp (t,x) = inverseFlowJacobian Xs (μ*t,x) := congrArg Ring.inverse hf
    change ‖velocityJacobian Xp (t,x)‖ ≤ _ ∧ ‖inverseFlowJacobian Xp (t,x)‖ ≤ _
    rw [hf,hb]
    exact hCaps ⟨μ*t,hMap t⟩ x
  · intro t ξ
    rw [hM]
    exact (physical.2 t ξ).2
  · intro t ξ
    rw [hm]
    exact (congrArg (fun A : Space →L[ℝ] Space =>
      (Ring.inverse A).adjoint (EulerPacketCrossProduct.cross (axis 0) (axis 1))) (physical.2 t ξ).1).symm

set_option maxHeartbeats 6000000 in
/-- Preserve the previous geometric-scale interface on the same ray. -/
theorem FirstOuterRayOnExactSeed.exists_physical_flow_with_geometry_scales
    {μ X Rm L Cflow Gbase : ℝ} (hμ : 0 < μ)
    {old : ExactOuterLayer μ (X^(1/4:ℝ)) 0} (ray : FirstOuterRayOnExactSeed μ X Rm L Cflow Gbase old) :
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let ℓ := Real.exp (-8*z)
    let G := 1+(1+Rm)*Real.log (X^L)
    0 < S → S/μ < old.target+6*outerSlowWidth z 0/μ →
    ∃ physical : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun z => old.flow.v z.1 z.2),
      physical.data.targetTime = outerSlowWidth z 0 ∧ physical.data.hchild = outerShearSize z 1 ∧
      physical.data.Θ ≤ 4*X^2 ∧ physical.data.ε = (X^500)⁻¹ ∧
      physical.data.σ = Real.sqrt ((X^2)⁻¹) := by
  intro z S ℓ G hS hLife
  obtain ⟨physical,hTarget,hChild,hΘ,hε,hσ,_,_,_⟩ :=
    ray.exists_physical_flow_with_geometry_and_frame_data hμ hS hLife
  exact ⟨physical,hTarget,hChild,hΘ,hε,hσ⟩

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- Preserve the previous public interface by forgetting only the extra scales. -/
theorem FirstOuterRayOnExactSeed.exists_physical_flow_with_geometry_scale
    {μ X Rm L Cflow Gbase : ℝ} (hμ : 0 < μ)
    {old : ExactOuterLayer μ (X^(1/4:ℝ)) 0} (ray : FirstOuterRayOnExactSeed μ X Rm L Cflow Gbase old) :
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let ℓ := Real.exp (-8*z)
    let G := 1+(1+Rm)*Real.log (X^L)
    0 < S → S/μ < old.target+6*outerSlowWidth z 0/μ →
    ∃ physical : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun z => old.flow.v z.1 z.2),
      physical.data.targetTime = outerSlowWidth z 0 ∧ physical.data.hchild = outerShearSize z 1 ∧
      physical.data.Θ ≤ 4*X^2 ∧ physical.data.ε = (X^500)⁻¹ := by
  intro z S ℓ G hS hLife
  obtain ⟨physical,hTarget,hChild,hΘ,hε,_⟩ :=
    ray.exists_physical_flow_with_geometry_scales hμ hS hLife
  exact ⟨physical,hTarget,hChild,hΘ,hε⟩

/-- Read the original target time and child shear on the same physical ray. -/
theorem FirstOuterRayOnExactSeed.exists_physical_flow_at_manuscript_target
    {μ X Rm L Cflow Gbase : ℝ} (hμ : 0 < μ)
    {old : ExactOuterLayer μ (X^(1/4:ℝ)) 0} (ray : FirstOuterRayOnExactSeed μ X Rm L Cflow Gbase old) :
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let ℓ := Real.exp (-8*z)
    let G := 1+(1+Rm)*Real.log (X^L)
    0 < S → S/μ < old.target+6*outerSlowWidth z 0/μ →
    ∃ physical : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun z => old.flow.v z.1 z.2),
      physical.data.targetTime = outerSlowWidth z 0 ∧ physical.data.hchild = outerShearSize z 1 := by
  intro z S ℓ G hS hLife
  have h := ray.exists_physical_flow_with_geometry_scale hμ hS hLife
  rcases h with ⟨physical,hTarget,hChild,_,_⟩
  exact ⟨physical,hTarget,hChild⟩

/-- The original physical ray entry point, with the target schedule
available from `exists_physical_flow_at_manuscript_target`. -/
theorem FirstOuterRayOnExactSeed.exists_physical_flow
    {μ X Rm L Cflow Gbase : ℝ} (hμ : 0 < μ)
    {old : ExactOuterLayer μ (X^(1/4:ℝ)) 0} (ray : FirstOuterRayOnExactSeed μ X Rm L Cflow Gbase old) :
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let ℓ := Real.exp (-8*z)
    let G := 1+(1+Rm)*Real.log (X^L)
    0 < S → S/μ < old.target+6*outerSlowWidth z 0/μ →
    Nonempty (FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun z => old.flow.v z.1 z.2)) := by
  intro z S ℓ G hS hLife
  obtain ⟨physical,_,_⟩ := ray.exists_physical_flow_at_manuscript_target hμ hS hLife
  exact ⟨physical⟩

set_option maxHeartbeats 15000000 in
/-- At the Mach numbers of the actual seed selection, the physical flow
fits strictly inside that same seed's lifetime. -/
theorem exists_exact_seed_with_actual_first_physical_flow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Gbase : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 1 ≤ Gbase ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/(Rm*L))
        let z := X^(1/4:ℝ)
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let T := 6*X^(-(498:ℝ))/μ
        let ℓ := Real.exp (-8*z)
        let G := 1+(1+Rm)*Real.log (X^L)
        0 < μ ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ z 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound T μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound T μ X Ch old.flow ∧
          SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) old.flow ∧
          S/μ < T ∧ Nonempty (FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G))
            (fun z => old.flow.v z.1 z.2)) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Gbase,hL,hInit,hState,hCh,hCflow,hGbase,hRay⟩ :=
    exists_exact_seed_with_actual_first_outer_ray basis hs hη hδ q bLin b hsq hLin hb hq
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Gbase,hL,hInit,hState,hCh,hCflow,hGbase,?_⟩
  have hRm : 0 < Rm := by
    have hs₀ := (by norm_num : (0:ℝ) < 5/2).trans hs
    dsimp only [Rm]
    positivity
  have schedule := eventually_first_seed_ray_schedule_at_mach (mul_pos hRm (zero_lt_one.trans_le hL))
    0 1 0 (by norm_num) 0
  filter_upwards [hRay,schedule] with μ seed window
  rcases seed with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,ray⟩
  have hWindow := window.physical_window hμ
  let X : ℝ := μ^(-1/(Rm*L))
  let z := X^(1/4:ℝ)
  have hx : 0 < X := (by norm_num : (0:ℝ) < 12000).trans_le hX
  have hPow : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    norm_num
  have hWidth : outerSlowWidth z 0 = X^(-(498:ℝ)) := by
    change ((z^4)^498)⁻¹ = _
    rw [hPow,Real.rpow_neg hx.le,Real.rpow_ofNat]
  have hEnd : old.target+6*outerSlowWidth z 0/μ = 6*X^(-(498:ℝ))/μ := by
    rw [hOld.target,zero_add,hWidth]
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow.2,?_⟩
  apply ray.exists_physical_flow hμ ((div_pos_iff_of_pos_right hμ).mp hWindow.1)
  exact hWindow.2.trans_eq hEnd.symm

set_option maxHeartbeats 15000000 in
/-- Pull the fixed linear label phase back by the actual inverse particle
map, and identify its material derivative and spatial differential on
both time faces with the transported phase. -/
theorem FirstOuterRayPhysicalFlow.closed_material_phase
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (m₀ : Space) :
    let I := Icc (0:ℝ) (S/μ)
    let slab := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := ray.maps z.1 z.2
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let l := innerSL ℝ m₀
    let φ (z : SpaceTime) := l (Y z)
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint m₀
    ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ m slab ∧
    (∀ (t : I) y, φ (t,X (t,y)) = l y) ∧
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) (innerSL ℝ (m (t,x))) x) ∧
    (∀ (t : I) y, m (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) ∧
    EqOn (fun z => fderivWithin ℝ φ slab z (1,v z)) 0 slab ∧
    (m₀ ≠ 0 → ∀ z ∈ slab, m z ≠ 0) :=
  ray.regular.material_phase_on_closed_slab ray.maps ray.time_pos ray.smooth_forward ray.smooth_inverse m₀

end ChaplyginBlowup.Seed
