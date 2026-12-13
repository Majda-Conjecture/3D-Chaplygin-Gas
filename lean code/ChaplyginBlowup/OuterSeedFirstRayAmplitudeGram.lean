import ChaplyginBlowup.OuterSeedFirstPacketNormalization
import ChaplyginBlowup.LinearEvolutionColumnComparison

/-! The first packet uses the homogeneous column of the same Gram evolution
that controls the transverse forcing at later profile orders. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace EulerLinearDuhamel
open scoped ContDiff NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev Variational

local notation "P₂" => EuclideanSpace ℝ (Fin 2)
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

private theorem first_gram_frame_normal_ne_zero : n₀ ≠ 0 := by
  rw [first_outer_phase_normal_eq_axis_two]
  exact norm_pos_iff.mp (by simp [axis,PiLp.norm_single])

set_option maxHeartbeats 14000000 in
/-- The actual uncut physical amplitude is the homogeneous column started
from the coordinates of the original polarization. This equality is on
the original label ball and includes both time faces. -/
theorem FirstOuterRayPhysicalFlow.amplitude_eq_gram_column
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hK : 0 < K)
    (R : P₂ →ₗᵢ[ℝ] Space) (hR : range R = {u : Space | ⟪n₀,u⟫_ℝ = 0})
    (z₀ : P₂) (hz₀ : R z₀ = axis 1) (y : Metric.closedBall (0:Space) ℓ) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let X (q : SpaceTime) := ray.maps q.1 q.2
    let Q (s : ℝ) := (velocityJacobian X (s,y)).comp R.toContinuousLinearMap
    let A (s : ℝ) := velocityJacobian v (flowLift X (s,y))
    ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (U : Evolution T ray.time_pos.le B),
      (∀ t : I, B t =
        -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp ((A t).comp (Q t))) →
      ∀ t : I, ray.data.w y (μ*t) = Q t (U.propagator t (leftEndpoint ray.time_pos.le) z₀) := by
  intro T I X Q A B U hB
  let D := ray.data
  let m (s : ℝ) := transportedPhaseCovector X n₀ (s,y)
  let z (s : ℝ) := D.w y (μ*s)
  let s₀ := leftEndpoint ray.time_pos.le
  have hScale : μ*T = S := by dsimp only [T]; field_simp
  have hSlow (s : ℝ) (hs : s ∈ I) : μ*s ∈ D.S := by
    rw [ray.window]
    exact ⟨mul_nonneg hμ.le hs.1,(mul_le_mul_of_nonneg_left hs.2 hμ.le).trans_eq hScale⟩
  have hJ (s : ℝ) (hs : s ∈ I) : IsUnit (velocityJacobian X (s,y)) :=
    ray.regular.jacobian_isUnit ⟨s,hs⟩ y
  have hm (s : ℝ) (hs : s ∈ I) : m s ≠ 0 := by
    intro h
    have hp := transportedPhaseCovector_pairing (hJ s hs) n₀ n₀
    change ⟪m s,velocityJacobian X (s,y) n₀⟫_ℝ = ⟪n₀,n₀⟫_ℝ at hp
    rw [h,inner_zero_left,real_inner_self_eq_norm_sq] at hp
    exact first_gram_frame_normal_ne_zero (norm_eq_zero.mp ((sq_eq_zero_iff).mp hp.symm))
  have hQ (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt Q ((A s).comp (Q s)) I s := by
    let C := ContinuousLinearMap.compL ℝ P₂ Space Space
    let post := (ContinuousLinearMap.apply ℝ (P₂ →L[ℝ] Space) R.toContinuousLinearMap).comp C
    have h := post.hasFDerivAt.comp_hasDerivWithinAt s (ray.regular.jacobian_rate ⟨s,hs⟩ y)
    change HasDerivWithinAt Q
      (((A s).comp (velocityJacobian X (s,y))).comp R.toContinuousLinearMap) I s at h
    rwa [comp_assoc] at h
  have hRange (s : ℝ) (hs : s ∈ I) : range (Q s) = {u : Space | ⟪m s,u⟫_ℝ = 0} := by
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      change ⟪m s,velocityJacobian X (s,y) (R w)⟫_ℝ = 0
      rw [transportedPhaseCovector_pairing (hJ s hs)]
      have hw : R w ∈ range R := ⟨w,rfl⟩
      rwa [hR] at hw
    · intro hu
      let J := velocityJacobian X (s,y)
      let Jinv := inverseFlowJacobian X (s,y)
      have hRecover : J (Jinv u) = u :=
        congrArg (fun L : Space →L[ℝ] Space => L u) (Ring.mul_inverse_cancel _ (hJ s hs))
      have hPre : Jinv u ∈ range R := by
        rw [hR]
        change ⟪n₀,Jinv u⟫_ℝ = 0
        rw [← transportedPhaseCovector_pairing (hJ s hs) n₀ (Jinv u)]
        change ⟪m s,J (Jinv u)⟫_ℝ = 0
        rwa [hRecover]
      obtain ⟨w,hw⟩ := hPre
      exact ⟨w,show J (R w) = u from (congrArg J hw).trans hRecover⟩
  have hGram (s : ℝ) (hs : s ∈ I) : IsUnit (gramOperator (Q s)) := by
    apply gramOperator_isUnit (Q s) (inv_pos.mpr hK)
    intro w
    rw [inv_mul_le_iff₀ hK]
    have hRecover : inverseFlowJacobian X (s,y) (Q s w) = R w :=
      congrArg (fun L : Space →L[ℝ] Space => L (R w)) (Ring.inverse_mul_cancel _ (hJ s hs))
    calc
      ‖w‖ = ‖inverseFlowJacobian X (s,y) (Q s w)‖ := by rw [hRecover,R.norm_map]
      _ ≤ K*‖Q s w‖ :=
        (inverseFlowJacobian X (s,y)).le_of_opNorm_le (ray.distortion ⟨s,hs⟩ y).2 _
  let w := traceExtension ray.time_pos.le (U.propagatorTrace s₀ z₀)
  let p (s : ℝ) := Q s (w s)
  have hPath (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt p (amplitudeRhs (A s) (m s) (p s)) I s := by
    have h := transversePropagator_physicalPath (Subset.rfl : I ⊆ Icc 0 T) Q A m U
      hQ hm hRange hGram (fun s hs e => by
        rw [hB ⟨s,hs⟩]
        rfl) s₀ z₀
    exact (h s hs).2
  have hActual (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt z (amplitudeRhs (A s) (m s) (z s)) I s := by
    let t : I := ⟨s,hs⟩
    have hTime : HasDerivWithinAt (fun r : ℝ => μ*r) μ I s := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul μ).hasDerivWithinAt (s := I)
    have h := (D.velocity_equation y (μ*s) (hSlow s hs)).scomp s hTime hSlow
    have hA : A s = μ • D.M y (μ*s) := ray.gradient t y
    have hm' : m s = D.r y (μ*s) := (ray.phaseNormal t y).symm
    rw [hA,hm',amplitudeRhs_scale_matrix]
    exact h
  let L (s : ℝ) := -(A s)+(2/‖m s‖^2) • (toSpanSingleton ℝ (m s)).comp ((innerSL ℝ (m s)).comp (A s))
  have hL (s : ℝ) (u : Space) : L s u = amplitudeRhs (A s) (m s) u := by
    simp only [L,amplitudeRhs,add_apply,neg_apply,smul_apply,comp_apply,toSpanSingleton_apply,
      innerSL_apply_apply,smul_smul,div_mul_eq_mul_div]
  have cA : ContinuousOn A I :=
    ray.regular.continuous_gradient.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs,mem_univ _⟩)
  have cm : ContinuousOn m I := by
    have h := (adjoint.continuous.comp_continuousOn ray.regular.continuous_inverse).clm_apply
      (continuousOn_const (c := n₀))
    exact h.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs,mem_univ _⟩)
  have cL : ContinuousOn L I := by
    have hScalar : ContinuousOn (fun s => (2:ℝ)/‖m s‖^2) I := continuousOn_const.div (cm.norm.pow 2)
      (fun s hs => pow_ne_zero _ (norm_ne_zero_iff.mpr (hm s hs)))
    have hSpan := (toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).continuous.comp_continuousOn cm
    have hInner := (innerSL ℝ (E := Space)).continuous.comp_continuousOn cm
    exact cA.neg.add (hScalar.smul (hSpan.clm_comp (hInner.clm_comp cA)))
  let C : Trace T (Space →L[ℝ] Space) :=
    ⟨fun t => L t,cL.comp_continuous continuous_subtype_val Subtype.property⟩
  have hLip (s : ℝ) (hs : s ∈ I) : LipschitzWith ‖C‖₊ (L s) :=
    (C ⟨s,hs⟩).lipschitz.weaken (NNReal.coe_le_coe.mp (C.norm_coe_le_norm ⟨s,hs⟩))
  have hInitJ : velocityJacobian X (0,y) = ContinuousLinearMap.id ℝ Space := by
    change fderiv ℝ (ray.maps 0 : Space → Space) y = _
    rw [show (ray.maps 0 : Space → Space) = id from funext ray.initial,fderiv_id]
  have hW (t : I) : w t = U.propagator t s₀ z₀ := by
    simp only [w,traceExtension,projIcc_of_mem ray.time_pos.le t.property,Subtype.coe_eta,
      Evolution.propagatorTrace_apply]
  have hStart : z 0 = p 0 := by
    change D.w y (μ*0) = Q 0 (w s₀)
    rw [mul_zero,ray.amplitude_initial,hW s₀,U.propagator_self,id_apply]
    change axis 1 = velocityJacobian X (0,y) (R z₀)
    rw [hInitJ,id_apply,hz₀]
  have hEq := eqOn_closedParticlePaths_of_same_velocity (fun q => L q.1 q.2) hLip hStart
    (fun s hs => (hL s (z s)).symm ▸ hActual s hs)
    (fun s hs => (hL s (p s)).symm ▸ hPath s hs)
  intro t
  exact (hEq t.property).trans (congrArg (Q t) (hW t))

set_option maxHeartbeats 16000000 in
/-- On the first exact parent, the actual homogeneous coordinates use
the same relative Gram estimate as the transverse recursion. Generator
and frame label bounds give the first label comparison for the actual
amplitude, without changing its normalization. -/
theorem FirstOuterRayPhysicalFlow.exists_gram_evolution_with_amplitude
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (hμ : 0 < μ) (hK : 0 < K)
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let X (q : SpaceTime) := ray.maps q.1 q.2
    let D := ray.data
    let L := Metric.closedBall (0:Space) ℓ
    let R := fixedTransverseFrame n₀ first_gram_frame_normal_ne_zero
    let Q (y : L) (t : I) := (velocityJacobian X (t,y)).comp R.toContinuousLinearMap
    let Q₁ (y : L) (t : I) := (velocityJacobian v (flowLift X (t,y))).comp (Q y t)
    let C := K^2*(560*D.Θ^10/D.ε)
    let s₀ := leftEndpoint ray.time_pos.le
    ∃ (F F₁ Z Z₁ : ℝ → ℝ) (geometry : EulerPacketMovingFrame.PhysicalGeometryConclusion D F F₁ Z Z₁)
      (hEnd : μ*T ≤ D.time D.H) (B : L → Trace T (P₂ →L[ℝ] P₂))
      (U : ∀ y, Evolution T ray.time_pos.le (B y)) (z₀ : P₂),
      (∀ y t, B y t =
        -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) ∧
      R z₀ = axis 1 ∧ ‖z₀‖ = 1 ∧
      (∀ y (t : I), D.w y (μ*t) = Q y t ((U y).propagator t s₀ z₀)) ∧
      let g := geometryActivationWeight geometry hμ.le hEnd
      (∀ t, 0 < g t) ∧ g s₀ = 1 ∧
      (∀ y (l t : I), l ≤ t → ‖(U y).propagator t l‖ ≤ C*g t/g l) ∧
      ∀ {b q : ℝ}, 0 ≤ b → 0 ≤ q →
        (∀ (y y' : L) (t : I), ‖B y' t-B y t‖ ≤ b*‖(y':Space)-(y:Space)‖) →
        (∀ (y y' : L) (t : I), ‖Q y' t-Q y t‖ ≤ q*‖(y':Space)-(y:Space)‖) →
        ∀ (y y' : L) (t : I), ‖D.w y' (μ*t)-D.w y (μ*t)‖ ≤
          (K*C^2*(t:ℝ)*b+C*q)*‖(y':Space)-(y:Space)‖*g t := by
  intro T I X D L R Q Q₁ C s₀
  obtain ⟨F,F₁,Z,Z₁,geometry,hEnd,B,U,hB,_,hg,hg₀,hProp⟩ := ray.exists_gram_evolution hμ hK
  have hR : range R = {u : Space | ⟪n₀,u⟫_ℝ = 0} :=
    range_fixedTransverseFrame n₀ first_gram_frame_normal_ne_zero
  have hAxis : (axis (1:Fin 3) : Space) ∈ range R := by
    rw [hR]
    change ⟪n₀,axis 1⟫_ℝ = 0
    rw [first_outer_phase_normal_eq_axis_two,real_inner_comm,Newtonian.inner_axis]
    simp [axis]
  obtain ⟨z₀,hz₀⟩ := hAxis
  have hz₁ : ‖z₀‖ = 1 := by
    rw [← R.norm_map,hz₀]
    simp [axis,PiLp.norm_single]
  have hActual (y : L) (t : I) : D.w y (μ*t) = Q y t ((U y).propagator t s₀ z₀) :=
    ray.amplitude_eq_gram_column hμ hK R hR z₀ hz₀ y (B y) (U y) (hB y) t
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,B,U,z₀,hB,hz₀,hz₁,hActual,hg,hg₀,hProp,?_⟩
  intro b q hb hq hGen hFrame y y' t
  let g := geometryActivationWeight geometry hμ.le hEnd
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (sq_nonneg _) (div_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans D.Theta_lower) _)) D.epsilon_pos.le)
  let d := ‖(y':Space)-(y:Space)‖
  let a := (U y).propagator t s₀ z₀
  let a' := (U y').propagator t s₀ z₀
  have hCol : ‖a'-a‖ ≤ C^2*g t*(t:ℝ)*(b*d) := by
    simpa only [hz₁,mul_one] using (U y).homogeneous_column_sub_le (U y') z₀ g hg hg₀
      hC (mul_nonneg hb (norm_nonneg _)) (hProp y) (hProp y') (hGen y y') t
  have hCol' : ‖a'‖ ≤ C*g t := by
    refine (le_opNorm _ _).trans ?_
    rw [hz₁,mul_one]
    have h : ‖(U y').propagator t s₀‖ ≤ C*g t/g s₀ := hProp y' s₀ t t.property.1
    rw [show g s₀ = 1 from hg₀,div_one] at h
    exact h
  have hQ (u : P₂) : ‖Q y t u‖ ≤ K*‖u‖ := by
    change ‖velocityJacobian X (t,y) (R u)‖ ≤ K*‖u‖
    rw [← R.norm_map u]
    exact (velocityJacobian X (t,y)).le_of_opNorm_le (ray.distortion t y).1 _
  have hSplit : Q y' t a'-Q y t a = Q y t (a'-a)+(Q y' t-Q y t) a' := by
    simp only [map_sub,sub_apply]
    abel
  rw [hActual y t,hActual y' t]
  change ‖Q y' t a'-Q y t a‖ ≤ _
  rw [hSplit]
  calc
    _ ≤ K*‖a'-a‖+‖Q y' t-Q y t‖*‖a'‖ :=
      (norm_add_le _ _).trans (add_le_add (hQ _) (le_opNorm _ _))
    _ ≤ K*(C^2*g t*(t:ℝ)*(b*d))+(q*d)*(C*g t) :=
      add_le_add (mul_le_mul_of_nonneg_left hCol hK.le)
        (mul_le_mul (hFrame y y' t) hCol' (norm_nonneg _) (mul_nonneg hq (norm_nonneg _)))
    _ = _ := by dsimp only [d]; ring

set_option maxHeartbeats 12500000 in
/-- The homogeneous column has actual smooth label dependence in the norm
of a continuous closed-time trace. The extension of the label family is
read from the same physical amplitude and inverse particle map. -/
theorem FirstOuterRayPhysicalFlow.exists_smooth_gram_columns
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (R : P₂ →ₗᵢ[ℝ] Space) (z₀ : P₂) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let L := Metric.closedBall (0:Space) ℓ
    let X (q : SpaceTime) := ray.maps q.1 q.2
    let Q (y : L) (t : I) := (velocityJacobian X (t,y)).comp R.toContinuousLinearMap
    let s₀ := leftEndpoint ray.time_pos.le
    ∀ (B : L → Trace T (P₂ →L[ℝ] P₂)) (U : ∀ y, Evolution T ray.time_pos.le (B y)),
      (∀ y (t : I), ray.data.w y (μ*t) = Q y t ((U y).propagator t s₀ z₀)) →
      ∃ W : Space → Trace T P₂, ContDiff ℝ ∞ W ∧
        (∀ (y : L) (t : I), W y t = (U y).propagator t s₀ z₀) ∧
        (∀ y : L, W y s₀ = z₀) ∧
        ∀ (y : L) (t : I), HasDerivWithinAt (traceExtension ray.time_pos.le (W y))
          (B y t (W y t)) I (t:ℝ) := by
  intro T I L X Q s₀ B U hColumn
  let Y (q : SpaceTime) := (ray.maps q.1).symm q.2
  let A (q : SpaceTime) := R.toContinuousLinearMap.adjoint.comp (velocityJacobian Y (flowLift X q))
  let S' := I ×ˢ (univ : Set Space)
  have hX : ContDiffOn ℝ ∞ (flowLift X) S' := contDiffOn_fst.prodMk ray.smooth_forward
  have hA : ContDiffOn ℝ ∞ A S' :=
    contDiffOn_const.clm_comp
      (((closedSlab_spatialJacobian_time_derivative ray.time_pos ray.smooth_inverse).1).comp hX
        (fun _ hz => ⟨hz.1,mem_univ _⟩))
  obtain ⟨G,hG,hRead⟩ := exists_smooth_closedTrace_of_joint ray.time_pos isOpen_univ A hA
  obtain ⟨raw,_,_,_,hRaw,_,hExact,_⟩ := ray.exists_packet_amplitude hμ hℓ
  let W (y : Space) := EulerContinuousTimeIntegral.multiplier (G y) (raw y)
  have hW : ContDiff ℝ ∞ W :=
    (EulerContinuousPathCalculus.contDiff_multiplier G (contDiffOn_univ.mp hG)).clm_apply hRaw
  have hValue (y : L) (t : I) : W y t = (U y).propagator t s₀ z₀ := by
    change G y t (raw y t) = _
    rw [hRead y (mem_univ _) t,hExact t y,hColumn y t]
    let v₀ := (U y).propagator t s₀ z₀
    have hXs : Differentiable ℝ (ray.maps t : Space → Space) :=
      (contDiffOn_univ.mp (ray.smooth_forward.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨t.property,mem_univ _⟩))).differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
    have hYs : Differentiable ℝ ((ray.maps t).symm : Space → Space) :=
      (contDiffOn_univ.mp (ray.smooth_inverse.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨t.property,mem_univ _⟩))).differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
    have hJ : velocityJacobian Y (flowLift X (t,y)) = inverseFlowJacobian X (t,y) :=
      (inverseFlowJacobian_eq_fderiv_symm ray.maps t y hXs hYs).symm
    have hInv : inverseFlowJacobian X (t,y) (velocityJacobian X (t,y) (R v₀)) = R v₀ :=
      congrArg (fun P : Space →L[ℝ] Space => P (R v₀))
        (Ring.inverse_mul_cancel _ (ray.regular.jacobian_isUnit t y))
    change R.toContinuousLinearMap.adjoint
      (velocityJacobian Y (flowLift X (t,y)) (velocityJacobian X (t,y) (R v₀))) = v₀
    rw [hJ,hInv]
    exact congrArg (fun P : P₂ →L[ℝ] P₂ => P v₀) R.adjoint_comp_self
  refine ⟨W,hW,hValue,?_,?_⟩
  · intro y
    rw [hValue y s₀,(U y).propagator_self,id_apply]
  · intro y t
    have hTrace : W y = (U y).propagatorTrace s₀ z₀ := ContinuousMap.ext (hValue y)
    rw [hTrace]
    exact (U y).propagatorTrace_hasDerivWithinAt s₀ t z₀

set_option maxHeartbeats 14000000 in
/-- Extend the actual Gram coefficient smoothly in the label variables,
keeping its exact value on the whole closed label ball. Together with
`exists_smooth_gram_columns`, this gives the coefficient and solution
traces needed to differentiate the same equation at the anchored time. -/
theorem FirstOuterRayPhysicalFlow.exists_smooth_gram_generator
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hK : 0 < K) (R : P₂ →ₗᵢ[ℝ] Space) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let L := Metric.closedBall (0:Space) ℓ
    let X (q : SpaceTime) := ray.maps q.1 q.2
    let Q (y : L) (t : I) := (velocityJacobian X (t,y)).comp R.toContinuousLinearMap
    let Q₁ (y : L) (t : I) := (velocityJacobian v (flowLift X (t,y))).comp (Q y t)
    ∀ (B : L → Trace T (P₂ →L[ℝ] P₂)),
      (∀ y t, B y t =
        -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
      ∃ A : Space → Trace T (P₂ →L[ℝ] P₂), ContDiff ℝ ∞ A ∧ ∀ y : L, A y = B y := by
  intro T I L X Q Q₁ B hB
  let S' := I ×ˢ (univ : Set Space)
  let F (z : SpaceTime) := (velocityJacobian X z).comp R.toContinuousLinearMap
  let J (z : SpaceTime) := velocityJacobian v (flowLift X z)
  let G (z : SpaceTime) := gramOperator (F z)
  have hF : ContDiffOn ℝ ∞ F S' :=
    ((closedSlab_spatialJacobian_time_derivative ray.time_pos ray.smooth_forward).1).clm_comp contDiffOn_const
  have hJ : ContDiffOn ℝ ∞ J S' :=
    ((closedSlab_spatialJacobian_time_derivative ray.time_pos ray.smooth_velocity).1).comp
      (contDiffOn_fst.prodMk ray.smooth_forward) (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hFadj : ContDiffOn ℝ ∞ (fun z => (F z).adjoint) S' :=
    (adjoint (𝕜 := ℝ) (E := P₂) (F := Space)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hF
  have hG : ContDiffOn ℝ ∞ G S' := hFadj.clm_comp hF
  have hUnit (z : SpaceTime) (hz : z ∈ S') : IsUnit (G z) := by
    let t : I := ⟨z.1,hz.1⟩
    apply gramOperator_isUnit (F z) (inv_pos.mpr hK)
    intro u
    rw [inv_mul_le_iff₀ hK]
    have hCancel : inverseFlowJacobian X z (F z u) = R u :=
      congrArg (fun A : Space →L[ℝ] Space => A (R u))
        (Ring.inverse_mul_cancel _ (ray.regular.jacobian_isUnit t z.2))
    calc
      ‖u‖ = ‖inverseFlowJacobian X z (F z u)‖ := by rw [hCancel,R.norm_map]
      _ ≤ K*‖F z u‖ := (inverseFlowJacobian X z).le_of_opNorm_le (ray.distortion t z.2).2 _
  have hInv : ContDiffOn ℝ ∞ (fun z => Ring.inverse (G z)) S' := by
    intro z hz
    obtain ⟨u,hu⟩ := hUnit z hz
    have hi : ContDiffAt ℝ ∞ (Ring.inverse : (P₂ →L[ℝ] P₂) → P₂ →L[ℝ] P₂) (G z) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hi.comp_contDiffWithinAt z (hG z hz)
  let A₀ (z : SpaceTime) :=
    -(2:ℝ) • ((Ring.inverse (G z)).comp (F z).adjoint).comp ((J z).comp (F z))
  have hA₀ : ContDiffOn ℝ ∞ A₀ S' :=
    ((hInv.clm_comp hFadj).clm_comp (hJ.clm_comp hF)).const_smul (-(2:ℝ))
  obtain ⟨A,hA,hRead⟩ := exists_smooth_closedTrace_of_joint ray.time_pos isOpen_univ A₀ hA₀
  refine ⟨A,contDiffOn_univ.mp hA,fun y => ContinuousMap.ext (fun t => ?_)⟩
  rw [hRead y (mem_univ _) t,hB y t]

end ChaplyginBlowup.Seed
