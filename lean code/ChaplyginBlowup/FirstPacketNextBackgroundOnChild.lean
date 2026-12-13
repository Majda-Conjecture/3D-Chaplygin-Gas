import ChaplyginBlowup.FirstPacketExactOuterChildOnRay
import ChaplyginBlowup.FirstPacketWeightedCorrectedState
import ChaplyginBlowup.FirstPacketCorrectedPhysicalMaps
import ChaplyginBlowup.FirstPacketNextScaleLogBudget
import ChaplyginBlowup.OuterClosedJointCoefficientExtension

/-! The corrected child has the physical state and particle-map inputs of
the next layer, at the original radius and the next manuscript scale. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 25000000 in
theorem exists_first_outer_child_next_background_budget :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
      (hμ : 0 < μ) (_hz : 0 ≤ z)
      {R : ℝ} {hf : 1 ≤ outerLayerFrequency z 0} {hR : 1 ≤ R}
      {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
      {Rmean U Pparent P₀ ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ},
      0 ≤ Bphys → 0 ≤ γ → S/μ ≤ R → R ≤ P₀^(276:ℕ) →
      ∀ child : ExactOuterLayer μ z 1,
      IsFirstPacketExactOuterChild (old := old) ray hμ hf hR q bLin b hb N Rmean U Pparent P₀
        (Real.exp (z^(3/2:ℝ)/4)) ε X Ch εsolver Csolver Bphys γ Cq Dq child →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      let G := 1+Real.log (outerLayerFrequency z 0)
      let y := outerFastScale z 1
      let d₀ := 1+bLin+9
      let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
      let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
      let Bflow := (dLow*Bphys)*G
      R ≤ Real.exp (z^(3/2:ℝ)/4) ∧ WeightedSeedStateClass child.flow T (5/4) R (Cw*G) ∧
        ContDiffOn ℝ ∞ (fun w : SpaceTime => (child.flow.v w.1 w.2,(child.flow.ρ w.1 w.2)⁻¹)) slab ∧
        (∀ (t : I) x, ‖child.flow.v t x‖ ≤ 1) ∧
        max 0 (Cw*G)+max 0 Bflow+Real.log (1+T)+Real.log R ≤ (Cw+dLow*Bphys+3)*(1+y^(3/4:ℝ)) ∧
        ∃ (Φ : ℝ → Space ≃ₜ Space) (distortion : ℝ),
          let forward (w : SpaceTime) := Φ w.1 w.2
          let inverse (w : SpaceTime) := (Φ w.1).symm w.2
          1 ≤ distortion ∧ Real.log distortion ≤ Bflow ∧ (∀ x, forward (0,x) = x) ∧
          ClosedSlabFlowRegularity T forward (Function.uncurry child.flow.v) ∧
          ContDiffOn ℝ ∞ forward slab ∧ ContDiffOn ℝ ∞ inverse slab ∧
          ∀ (t : I) x, ‖velocityJacobian forward (t,x)‖ ≤ distortion ∧
            ‖inverseFlowJacobian forward (t,x)‖ ≤ distortion := by
  obtain ⟨Cw,hCw,read⟩ := exists_first_packet_weighted_corrected_state
  refine ⟨Cw,hCw,?_⟩
  intro μ z S ℓ K old ray hμ hz R hf hR q bLin b hb N Rmean U Pparent P₀ ε X Ch εsolver
    Csolver Bphys γ Cq Dq hB hγ hTR radius child data T I slab G y d₀ k₀ dLow Bflow
  obtain ⟨_target,_clock,_matrix,_cap,_normal,_amplitude,_coupling,_tilt,prepared⟩ := data
  obtain ⟨_F,_F₁,_V,_V₁,_geometry,_hEnd,_a,_profiles,_leading,_hg,_hg₀,_P,_parity,_second,_cost,
    atSum,low,_graphs,_radial,phase⟩ := prepared
  obtain ⟨_hessian,exactFlow⟩ := atSum
  obtain ⟨weighted,smooth,speed⟩ := read hγ exactFlow
  obtain ⟨Φ,D,hD,logD,start,regular,forward,inverse,dist⟩ := exactFlow.closed_physical_particle_maps
  obtain ⟨_old,_phase,_normal,_levels,finiteSmooth,_⟩ :=
    phase (freq := outerLayerFrequency z 0) (zero_lt_one.trans_le hf).ne'
  obtain ⟨v,hv,_slices,same⟩ := exists_joint_contDiffTwo_extension_of_closed_smooth ray.time_pos finiteSmooth.fst
  have quarter : R ≤ Real.exp (z^(3/2:ℝ)/4) := radius.trans ((low.2 v hv same).2.2.2.1)
  have hdLow : 0 ≤ dLow := Nat.cast_nonneg _
  have budget := first_packet_next_scale_log_budget hz ray.time_pos.le hR hTR quarter hCw.le (mul_nonneg hdLow hB)
  refine ⟨quarter,weighted,smooth,speed,budget,Φ,D,hD,?_,start,regular,forward,inverse,dist⟩
  exact logD.trans_eq (mul_assoc dLow Bphys G).symm

end ChaplyginBlowup.Seed
