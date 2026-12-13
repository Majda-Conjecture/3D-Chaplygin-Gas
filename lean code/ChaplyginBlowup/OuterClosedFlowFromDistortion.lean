import ChaplyginBlowup.ClosedSlabActualFlowGeometry
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema
import ChaplyginBlowup.OuterClosedFlowJacobianLipschitz
import ChaplyginBlowup.OuterLocalizedClosedParticleFlow

/-! Identify the physical flow with the already bounded forward and
inverse maps, then recover its spatial jets on the same closed slab. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 6000000 in
theorem exists_closed_flow_geometry_from_distortion {T : ℝ} (hT : 0 < T)
    {support : Set Space} (compact : IsCompact support)
    (v : SpaceTime → Space) (Φ : ℝ → Space ≃ₜ Space) (V L K H : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    ContDiffOn ℝ ∞ v S →
    (∀ t ∈ I, ∀ x ∉ support, v (t,x) = 0) →
    (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ V ∧ ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ t ∈ I, LipschitzWith H (fun x => velocityJacobian v (t,x))) →
    (∀ x, Φ 0 x = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => Φ s x) (v (t,Φ t x)) I t) →
    (∀ t ∈ I, LipschitzWith K (Φ t : Space → Space) ∧ LipschitzWith K ((Φ t).symm : Space → Space)) →
    ClosedSlabFlowRegularity T X v ∧
    (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) ∧
    (∀ t : I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) ∧
    (∀ t : I, eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K) ∧
    (∀ t : I, eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K) ∧
    (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2) S) ∧
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => X (t,x)-x)) ∧
    ∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (fun y => X (t,y)) x‖ ≤ T*(H:ℝ)*(K:ℝ)^4 := by
  intro I S X sv off cap grad start ode distortion
  obtain ⟨Ψ,_,_,sX,sY,_,_,unit,unique⟩ := exists_smooth_closed_particle_flow_of_velocity hT v V L
    sv (fun t ht x => (cap t ht x).1) (fun t ht x => (cap t ht x).2)
  have he := unique Φ start ode
  have hX : ContDiffOn ℝ ∞ X S := sX.congr (fun z hz => congrArg (fun P : Space ≃ₜ Space => P z.2) (he hz.1))
  have hY : ContDiffOn ℝ ∞ (fun z : SpaceTime => (Φ z.1).symm z.2) S :=
    sY.congr (fun z hz => congrArg (fun P : Space ≃ₜ Space => P.symm z.2) (he hz.1))
  have slice {F : SpaceTime → Space} (hs : ContDiffOn ℝ ∞ F S) (t : I) :
      ContDiff ℝ ∞ (fun x => F (t,x)) :=
    contDiffOn_univ.mp (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hF (t : I) : ContDiff ℝ ∞ (Φ t : Space → Space) := slice hX t
  have hG (t : I) : ContDiff ℝ ∞ ((Φ t).symm : Space → Space) := slice hY t
  have hDet (t : I) (x : Space) : (Piola.jacobian (fun a => X (t,a)) x).det ≠ 0 := by
    have h := unit t t.property x
    change IsUnit (velocityJacobian (fun z : SpaceTime => Ψ z.1 z.2) (t,x)) at h
    have hunit : IsUnit (velocityJacobian X (t,x)) := by
      change IsUnit (fderiv ℝ (Φ t : Space → Space) x)
      rw [he t.property]
      exact h
    rw [Piola.jacobian_eq_matrix ((hF t).differentiable (by simp) x), LinearMap.det_toMatrix,
      ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
    exact ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hunit
  have bounds (t : I) (x : Space) :
      ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K := by
    have hInv := inverseFlowJacobian_eq_fderiv_symm Φ t x
      ((hF t).differentiable (by simp)) ((hG t).differentiable (by simp))
    refine ⟨norm_fderiv_le_of_lipschitz ℝ (distortion t t.property).1,?_⟩
    rw [hInv]
    exact norm_fderiv_le_of_lipschitz ℝ (distortion t t.property).2
  obtain ⟨jets,read,spatial,_⟩ := Seed.exists_compactSlab_physicalL2Jets hT compact sv off
  have words (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => v (t,x)) :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (le_refl (n+2)) (jets 0) _
      (slice sv) (spatial 0 (n+2)) (read 0 [])
  obtain ⟨_,_,_,_,_,_,flow,_,_,_,_,hJet,_⟩ := exists_closedSlabActualFlowGeometry hT Φ v L K
    start (fun t => ode t t.property) sv.continuousOn (slice sv) words
    (fun t x => (cap t t.property x).2) hDet (fun t x => (bounds t x).2)
  have hout (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ support) : X (t,x)-x = 0 := by
    have lip (s : ℝ) (hs : s ∈ I) : LipschitzWith L (fun y => v (s,y)) :=
      lipschitzWith_of_nnnorm_fderiv_le ((slice sv ⟨s,hs⟩).differentiable (by simp))
        (fun y => NNReal.coe_le_coe.mp (cap s hs y).2)
    have fixed (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun _ : ℝ => x) (v (s,x)) I s := by
      rw [off s hs x hx]
      exact hasDerivWithinAt_const s I x
    exact sub_eq_zero.mpr (eqOn_closedParticlePaths_of_same_velocity v lip (start x)
      (fun s hs => ode s hs x) fixed ht)
  have smooth : ContDiffOn ℝ ∞ (fun z => X z-z.2) S := hX.sub contDiff_snd.contDiffOn
  obtain ⟨J,rep,sp,_⟩ := Seed.exists_compactSlab_physicalL2Jets hT compact smooth hout
  have disp (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => X (t,x)-x) :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (le_refl (n+2)) (J 0) _
      (slice smooth) (sp 0 (n+2)) (rep 0 [])
  have es := forward_inverse_essSup_of_flowJacobian_bounds (K := (K:ℝ)) Φ
    (fun t => (hF t).differentiable (by simp)) (fun t => (hG t).differentiable (by simp)) bounds
  exact ⟨flow,hF,hG,fun t => (es t).1,fun t => (es t).2,hJet,disp,
    fun t => flow.norm_second_spatial_derivative_le hT.le start K H
      (fun q hq => bounds ⟨q,hq⟩) (fun q hq => (distortion q hq).1) grad t t.property⟩

end ChaplyginBlowup.Acoustic
