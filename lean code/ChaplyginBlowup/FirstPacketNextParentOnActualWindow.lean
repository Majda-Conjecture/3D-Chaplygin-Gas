import ChaplyginBlowup.FirstPacketSelectedScheduledChildAtMach
import ChaplyginBlowup.OuterExactParentClassOnNextWindow
import ChaplyginBlowup.ExactOuterNextPacketWindow
import ChaplyginBlowup.ClosedSlabFlowOnShorterWindow

/-! The actual first corrected child as parent of the second packet.
Its own frame fixes the new interval before the next radius and profiles
are selected. The physical state and particles are the same on both slabs. -/

noncomputable section
open Set Filter
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- The actual positive activation, physical clock and inputs at any
next radius on the time interval prescribed by the first child's frame. -/
def FirstChildOnNextPacketWindow {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (U Rold Bflow Cnext : ℝ) : Prop :=
  let t := child.nextPacketTarget
  let T := child.nextPacketStop
  let I := Icc (0:ℝ) T
  let slab := I ×ˢ (univ : Set Space)
  let W (w : SpaceTime) := (child.flow.v w.1 w.2,(child.flow.ρ w.1 w.2)⁻¹)
  0 < child.target ∧ child.target < t ∧ outerSlowWidth z 1/(2*μ) ≤ t-child.target ∧
  t-child.target ≤ 2*outerSlowWidth z 1/μ ∧ t < T ∧ T < U ∧ SolvesOn child.flow T ∧
  ContDiffOn ℝ ∞ W slab ∧
  ∃ (Φ : ℝ → Space ≃ₜ Space) (D : ℝ),
    let X (w : SpaceTime) := Φ w.1 w.2
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    1 ≤ D ∧ Real.log D ≤ Bflow ∧ (∀ x, Φ 0 x = x) ∧
    ClosedSlabFlowRegularity T X (Function.uncurry child.flow.v) ∧
    ContDiffOn ℝ ∞ X slab ∧ ContDiffOn ℝ ∞ Y slab ∧
    (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ D ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ D) ∧
    FirstOuterScheduledPhysicalJets U Rold (outerFastScale z 1) child.flow Φ ∧
    ∀ R : ℝ, 1 ≤ R → NextPacketParentDerivativeClass T R (outerFastScale z 2) Cnext child.flow Φ

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 25000000 in
theorem exists_first_child_on_next_packet_window :
    ∃ Zmin Cnext : ℝ, 2 ≤ Zmin ∧ 0 < Cnext ∧
    ∀ {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)) (hμ : 0 < μ),
      Zmin ≤ z → ray.data.targetTime = outerSlowWidth z 0 →
      S = ray.data.targetTime+6*outerSlowWidth z 1 →
    ∀ {R : ℝ} {hf : 1 ≤ outerLayerFrequency z 0} {hR : 1 ≤ R}
      {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
      {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ},
      0 ≤ γ →
      FirstPacketScheduledExactChildOnRay (old := old) ray hμ hf hR q bLin b hb N Rmean U Pparent P₀
        Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq →
      let d₀ := 1+bLin+9
      let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
      let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
      let Bflow := (dLow*Bphys)*(1+Real.log (outerLayerFrequency z 0))
      ∃ child : ExactOuterLayer μ z 1,
        IsFirstPacketExactOuterChild (old := old) ray hμ hf hR q bLin b hb N Rmean U Pparent P₀
          Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child ∧
        FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext := by
  obtain ⟨Zmin,hZ,clock⟩ := exists_exact_outer_next_packet_window_threshold
  obtain ⟨Cw,hCw,stateData⟩ := exists_first_packet_weighted_corrected_state
  obtain ⟨C,hC,parentData⟩ := exists_exact_parent_class_on_next_packet_window
  refine ⟨Zmin,C*(1+Cw),hZ,by positivity,?_⟩
  intro μ z S ℓ K old ray hμ hz target window R hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter
    ε X Ch εsolver Csolver Bphys γ Cq Dq hγ selected d₀ k₀ dLow Bflow
  obtain ⟨child,cert,Φ,D,hD,logD,start,regular,smoothX,smoothY,jac,jets⟩ := selected
  refine ⟨child,cert,?_⟩
  have hz₁ : 1 ≤ z := one_le_two.trans (hZ.trans hz)
  have physicalStop : child.target+6*outerSlowWidth z 1/μ = S/μ := by
    rw [cert.1,← add_div,← window]
  have positive : 0 < child.target := by
    rw [cert.1,target]
    exact div_pos (outerSlowWidth_pos hz₁ 0) hμ
  obtain ⟨advance,lower,upper,past,inside⟩ := clock hμ hz child
  have nextPos := (positive.trans advance).trans past
  have nextInside := inside.trans_eq physicalStop
  have solves : SolvesOn child.flow (S/μ) := physicalStop ▸ child.solves
  obtain ⟨_target,_clock,_matrix,_cap,_normal,_amp,_coupling,_tilt,prepared⟩ := cert
  obtain ⟨_F,_F₁,_V,_V₁,_geometry,_end,_a,_profiles,_leading,_hg,_hg₀,_P,_parity,_second,_cost,
    atSum,_low,_graphs,_radial,_phase⟩ := prepared
  obtain ⟨weighted,smooth,_speed⟩ := stateData hγ atSum.2
  let y := outerFastScale z 1
  have hy : 1 ≤ y := one_le_pow₀ hz₁
  have scale : Real.log (outerLayerFrequency z 0) = y^(3/4:ℝ) := by
    change Real.log (Real.exp (z^(3/2:ℝ))) = (z^2)^(3/4:ℝ)
    rw [Real.log_exp,← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hz₁)]
    norm_num
  rw [scale] at weighted
  have delivered (R' : ℝ) (hR' : 1 ≤ R') := parentData (T := child.nextPacketStop) (R := R')
    hy hR hCw.le solves weighted smooth regular smoothX smoothY jets nextPos nextInside.le hR'
  have sub : Icc (0:ℝ) child.nextPacketStop ⊆ Icc 0 (S/μ) := Icc_subset_Icc_right nextInside.le
  have shortSlab := Set.prod_mono sub (Subset.rfl : (univ : Set Space) ⊆ univ)
  obtain ⟨nextSol,nextSmooth,_jetsAtOne⟩ := delivered 1 le_rfl
  exact ⟨positive,advance,lower,upper,past,nextInside,nextSol,nextSmooth,Φ,D,hD,logD,start,
    regular.on_shorter_window nextInside.le,smoothX.mono shortSlab,smoothY.mono shortSlab,
    fun t x => jac ⟨t,sub t.property⟩ x,jets,fun R' hR' => (delivered R' hR').2.2⟩

end ChaplyginBlowup.Seed
