import ChaplyginBlowup.OuterSeedFirstRayPhysicalFlow
import ChaplyginBlowup.TransverseGeometryFromActualClosedFlow
import ChaplyginBlowup.TransverseHistoryExactParticleFlow

/-! Construct the physical Gram evolutions of the first actual ray and
apply the relative propagator estimate to their common activation weight. -/

noncomputable section
open Set ContinuousLinearMap EulerLinearDuhamel EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev Variational

local notation "P₂" => EuclideanSpace ℝ (Fin 2)
local notation "m₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

private theorem first_phase_normal_ne_zero : m₀ ≠ 0 := by
  have hCross : m₀ = axis 2 := by
    ext i
    fin_cases i <;> norm_num [EulerPacketCrossProduct.cross,cross_apply,axis,PiLp.single_apply,Pi.single_apply,
      show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
      show (0:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,
      show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide]
    all_goals rfl
  have hn : ‖axis (2:Fin 3)‖ = 1 := by simp [axis,PiLp.norm_single]
  rw [hCross]
  exact norm_pos_iff.mp (by rw [hn]; norm_num)

set_option maxHeartbeats 21000000 in
/-- The physical generator, its evolution, and the common activation weight
are obtained from the very same flow as the first geometric comparison. -/
theorem FirstOuterRayPhysicalFlow.exists_gram_evolution
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (hμ : 0 < μ) (hK : 0 < K)
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let X (z : SpaceTime) := ray.maps z.1 z.2
    let D := ray.data
    let L := Metric.closedBall (0:Space) ℓ
    let R := (fixedTransverseFrame m₀ first_phase_normal_ne_zero).toContinuousLinearMap
    let Q (y : L) (t : I) := (velocityJacobian X (t,y)).comp R
    let Q₁ (y : L) (t : I) := (velocityJacobian v (flowLift X (t,y))).comp (Q y t)
    ∃ (F F₁ Z Z₁ : ℝ → ℝ) (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁)
      (hEnd : μ*T ≤ D.time D.H) (B : L → Trace T (P₂ →L[ℝ] P₂))
      (U : ∀ y, Evolution T ray.time_pos.le (B y)),
      (∀ y t, B y t =
        -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) ∧
      (∀ y, (U y).forward (leftEndpoint ray.time_pos.le) = ContinuousLinearMap.id ℝ P₂) ∧
      let g := geometryActivationWeight geometry hμ.le hEnd
      (∀ t, 0 < g t) ∧ g (leftEndpoint ray.time_pos.le) = 1 ∧
      ∀ y (l t : I), l ≤ t →
        ‖(U y).propagator t l‖ ≤ (K^2*(560*D.Θ^10/D.ε))*g t/g l := by
  classical
  intro T I X D L R Q Q₁
  have hScale : μ*T = S := by dsimp only [T]; field_simp
  have hSlab : D.S ⊆ Icc 0 (μ*T) := by rw [ray.window,hScale]
  have hEnd : μ*T ≤ D.time D.H := by rw [ray.horizon,hScale]
  let s := leftEndpoint ray.time_pos.le
  have hStart : D.t₀ = μ*(s:ℝ) := by rw [ray.start]; exact (mul_zero μ).symm
  let frame := fixedTransverseFrame m₀ first_phase_normal_ne_zero
  have cQ (y : L) : Continuous (Q y) := by
    have hEmbed : Continuous (fun t : I => ((t:ℝ),(y:Space))) :=
      continuous_subtype_val.prodMk continuous_const
    have hMaps : MapsTo (fun t : I => ((t:ℝ),(y:Space))) univ (I ×ˢ (univ : Set Space)) :=
      fun t _ => ⟨t.property,mem_univ _⟩
    have hJ := continuousOn_univ.mp
      (ray.regular.continuous_forward.comp hEmbed.continuousOn hMaps)
    exact hJ.clm_comp continuous_const
  have cQ₁ (y : L) : Continuous (Q₁ y) := by
    have hEmbed : Continuous (fun t : I => ((t:ℝ),(y:Space))) :=
      continuous_subtype_val.prodMk continuous_const
    have hMaps : MapsTo (fun t : I => ((t:ℝ),(y:Space))) univ (I ×ˢ (univ : Set Space)) :=
      fun t _ => ⟨t.property,mem_univ _⟩
    have hA := continuousOn_univ.mp
      (ray.regular.continuous_gradient.comp hEmbed.continuousOn hMaps)
    exact hA.clm_comp (cQ y)
  have hGram (y : L) (t : I) : IsUnit (gramOperator (Q y t)) := by
    apply gramOperator_isUnit (Q y t) (inv_pos.mpr hK)
    intro u
    rw [inv_mul_le_iff₀ hK]
    let J := velocityJacobian X (t,y)
    have cancel : inverseFlowJacobian X (t,y) (Q y t u) = frame u :=
      congrArg (fun A : Space →L[ℝ] Space => A (frame u))
        (Ring.inverse_mul_cancel J (ray.regular.jacobian_isUnit t y))
    calc
      ‖u‖ = ‖inverseFlowJacobian X (t,y) (Q y t u)‖ := by rw [cancel,frame.norm_map]
      _ ≤ K*‖Q y t u‖ := (inverseFlowJacobian X (t,y)).le_of_opNorm_le (ray.distortion t y).2 _
  let P (y : L) (t : I) := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
  have cB (y : L) : Continuous (fun t : I => -(2:ℝ) • (P y t).comp (Q₁ y t)) := by
    have hAdj := ContinuousLinearMap.adjoint.continuous.comp (cQ y)
    have hG : Continuous (fun t : I => gramOperator (Q y t)) := hAdj.clm_comp (cQ y)
    have hInv : Continuous (fun t : I => Ring.inverse (gramOperator (Q y t))) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (differentiableAt_inverse (𝕜 := ℝ) (hGram y t)).continuousAt.comp
          (f := fun r : I => gramOperator (Q y r)) (x := t) hG.continuousAt)
    have hP : Continuous (fun t : I => (P y t).comp (Q₁ y t)) :=
      (hInv.clm_comp hAdj).clm_comp (cQ₁ y)
    exact hP.const_smul (-(2:ℝ))
  let B (y : L) : Trace T (P₂ →L[ℝ] P₂) := ⟨_,cB y⟩
  have hB (y : L) (t : I) : B y t = -(2:ℝ) • (P y t).comp (Q₁ y t) := rfl
  choose U hU using fun y : L => Evolution.exists_of_continuousGenerator ray.time_pos.le (B y)
  obtain ⟨F,F₁,Z,Z₁,hGeometry⟩ := ray.geometry
  let g := geometryActivationWeight hGeometry hμ.le hEnd
  refine ⟨F,F₁,Z,Z₁,hGeometry,hEnd,B,U,hB,hU,geometryActivationWeight_pos hGeometry hμ.le hEnd,?_,?_⟩
  · apply geometryActivationWeight_eq_one hGeometry hμ.le hEnd
    exact hStart.ge
  · intro y l t hlt
    have bound := Ray.PhysicalGeometryConclusion.normalized_gramPropagator_bound_from_closedFlow
      hGeometry y y ray.time_pos.le hμ hSlab hEnd s hStart ray.regular frame first_phase_normal_ne_zero
      (range_fixedTransverseFrame m₀ first_phase_normal_ne_zero)
      (fun t _ => ray.gradient t y) (fun t _ => ray.phaseNormal t y) hK (fun t => ray.distortion t y) (U y)
      (hB y)
    exact bound.2.2 l t l.property.1 hlt

end ChaplyginBlowup.Seed
