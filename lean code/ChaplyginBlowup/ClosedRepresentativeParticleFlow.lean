import ChaplyginBlowup.OuterReflectedParticleFlow
import ChaplyginBlowup.OuterClosedBackgroundIdentification
import ChaplyginBlowup.ClosedParticleFlowReflection

/-! The reflected particle flow is the prescribed physical flow on the
whole closed slab. Its open collar uses the same coefficient representative. -/

noncomputable section
open Set Filter
open scoped ContDiff NNReal Topology
namespace ChaplyginBlowup.Acoustic

/-- Construct the C² flow required by the inverse, and identify it with
the given initialized physical homeomorphisms at both time endpoints. -/
theorem ClosedSoundVelocityRepresentatives.exists_same_closed_particle_flow
    {T m : ℝ} {hT : 0 < T} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (A : ClosedSoundVelocityRepresentatives hT m c v)
    (Φ : ℝ → Space ≃ₜ Space) (initial : ∀ x, Φ 0 x = x)
    (rate : ∀ (t : Icc (0:ℝ) T) x,
      HasDerivWithinAt (fun s => Φ s x) (v (t,Φ t x)) (Icc 0 T) (t:ℝ)) :
    let e := min A.η (T/8)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (-e) (T+e) ×ˢ (univ : Set Space)
    let U := Ioo (-A.η) (T+A.η) ×ˢ (univ : Set Space)
    0 < e ∧ IsOpen O ∧ S ⊆ O ∧
    ∃ Ψ : ℝ → Space ≃ₜ Space,
      let X (z : SpaceTime) := Ψ z.1 z.2
      let Y (z : SpaceTime) := (Ψ z.1).symm z.2
      EqOn Ψ Φ I ∧ Continuous X ∧ Continuous Y ∧ ContDiffOn ℝ 2 X O ∧
      ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
      MapsTo (flowLift X) O U ∧ EqOn (directional (1,0) X) (A.V ∘ flowLift X) O ∧
      (∀ x, X (0,x) = x) ∧
      ∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (A.V (t,X (t,x))) I (t:ℝ) := by
  intro e I S O U
  have smooth : ContDiffOn ℝ ∞ v S := A.velocity_closed.congr A.velocity_agree.symm
  obtain ⟨Mv,Kv,_Mc,_Kc,caps⟩ := A.caps
  have originalCaps (t : ℝ) (ht : t ∈ I) (x : Space) :
      ‖v (t,x)‖ ≤ Mv ∧ ‖velocityJacobian v (t,x)‖ ≤ Kv := by
    simpa only [velocityJacobian,
      A.velocity_agree (show (t,x) ∈ S from ⟨ht,mem_univ _⟩),
      eq_spatial_slice_of_eqOn A.velocity_agree ht] using
        And.intro (caps t x).1 (caps t x).2.1
  obtain ⟨Ψ,cX,cY,joint,sX,sY,start,ode,closedRate⟩ :=
    exists_particle_flow_of_reflected_closed_velocity hT v Mv Kv smooth
      (fun t ht x => (originalCaps t ht x).1) (fun t ht x => (originalCaps t ht x).2)
  have lipschitz (t : ℝ) (ht : t ∈ I) : LipschitzWith Kv (fun x => v (t,x)) :=
    (eq_spatial_slice_of_eqOn A.velocity_agree ht) ▸
      lipschitzWith_of_nnnorm_fderiv_le ((A.velocity_slice t).differentiable (by simp))
        (fun x => NNReal.coe_le_coe.mp (caps t x).2.1)
  have same : EqOn Ψ Φ I := fun t ht => Homeomorph.ext fun x =>
    eqOn_closedParticlePaths_of_same_velocity v lipschitz ((start x).trans (initial x).symm)
      (fun s hs => closedRate s hs x) (fun s hs => rate ⟨s,hs⟩ x) ht
  have positive : 0 < e := lt_min A.hη (div_pos hT (by norm_num))
  have smaller : O ⊆ Ioo (-(T/8)) (T+T/8) ×ˢ (univ : Set Space) :=
    Set.prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_right A.η (T/8)))
      (add_le_add le_rfl (min_le_right A.η (T/8)))) Subset.rfl
  refine ⟨positive,isOpen_Ioo.prod isOpen_univ,?_,Ψ,same,cX,cY,joint.mono smaller,
    sX,sY,?_,?_,start,?_⟩
  · exact fun z hz => ⟨⟨by linarith only [hz.1.1,positive],
      by linarith only [hz.1.2,positive]⟩,mem_univ _⟩
  · exact fun z hz => ⟨⟨(neg_le_neg (min_le_left A.η (T/8))).trans_lt hz.1.1,
      hz.1.2.trans_le (add_le_add le_rfl (min_le_left A.η (T/8)))⟩,mem_univ _⟩
  · simpa only [A.velocity_eq] using ode.mono smaller
  · exact fun t x => (A.velocity_agree
      (show ((t:ℝ),Ψ t x) ∈ S from ⟨t.property,mem_univ _⟩)).symm ▸ closedRate t t.property x

end ChaplyginBlowup.Acoustic
