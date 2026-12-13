import ChaplyginBlowup.FirstPacketNextParentOnActualWindow
import ChaplyginBlowup.FirstPacketActualParentSobolevPaths
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! The exact corrected state carries its own unweighted Sobolev paths
onto any shorter physical closed window. -/

noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

set_option maxRecDepth 13000 in
set_option maxHeartbeats 18000000 in
/-- Read the background trace from the original Newton-corrected
physical state and preserve both time faces under restriction. -/
theorem FirstPacketExactStateFlowAtRadius.closed_background_paths_on_shorter_window
    {T S freq R : ℝ} {hT : 0 < T} {hf : 1 ≤ freq} {hR : 1 ≤ R}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {Z : SpaceTime → SoundState} {f : Flow}
    {Cinv κ₀ Qmax ε C Bphys γ Cq Dq : ℝ}
    (data : FirstPacketExactStateFlowAtRadius hT hf hR q bLin b hb N Z f Cinv κ₀ Qmax ε C Bphys γ Cq Dq)
    (hS : 0 < S) (hST : S ≤ T) :
    ∃ Bg : List Space → Trace S EnergySpace,
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Bg l t)) ∧
      (∀ t : Icc (0:ℝ) S, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => flowSoundField f (t,x)) ∧
      Nonempty (ClosedBackgroundSobolevPath hS (fun p : SpaceTime => (f.ρ p.1 p.2)⁻¹) 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hS (Function.uncurry f.v) 0) := by
  obtain ⟨_slices,_base,_baseTrace,_reflect,_finite,_joint,_trial,_z,u,_U,_ζ,identity,_solves,
    _initial,_decay,_regularity,_parity,_range,_six,_gap,_history,_gate,_price,_accuracy,_constraint,
    _trace,_smooth,_time,_diff,_jet,_weak,_sob,_point,c,v,_Bg,_g,_Φ,_hc,_hv,_velocitySmooth,
    ⟨Pc⟩,⟨Pv⟩,agrees,_maps⟩ := data
  let c₀ (p : SpaceTime) := (f.ρ p.1 p.2)⁻¹
  let v₀ := Function.uncurry f.v
  have read (t : Icc (0:ℝ) T) (x : Space) : c₀ (t,x) = c (t,x) ∧ v₀ (t,x) = v (t,x) := by
    dsimp only [c₀,v₀]
    rw [identity]
    change (((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹)⁻¹ = c (t,x) ∧
      (u (projIcc 0 T hT.le (t:ℝ)) x).snd = v (t,x)
    rw [projIcc_of_mem hT.le t.property,inv_inv]
    exact ⟨(agrees t x).1.symm,(agrees t x).2.symm⟩
  let slab := Icc (0:ℝ) S ×ˢ (univ : Set Space)
  have cEq : EqOn c₀ c slab := fun p hp => (read ⟨p.1,hp.1.1,hp.1.2.trans hST⟩ p.2).1
  have vEq : EqOn v₀ v slab := fun p hp => (read ⟨p.1,hp.1.1,hp.1.2.trans hST⟩ p.2).2
  let Cₛ := (Pc.restrict_time hS hST).of_eqOn cEq
  let Vₛ := (Pv.restrict_time hS hST).of_eqOn vEq
  obtain ⟨joint⟩ := exists_joint_closed_background_path Cₛ Vₛ
  exact ⟨joint.value,joint.valueSpatial,fun t => by
    simpa only [sub_zero,flowSoundField] using joint.represents t,⟨Cₛ⟩,⟨Vₛ⟩⟩

set_option maxRecDepth 13500 in
set_option maxHeartbeats 19000000 in
/-- The next physical window gets the original exact first child's
Sobolev paths, including its value, rate, and acceleration. -/
theorem IsFirstPacketExactOuterChild.closed_background_paths_on_next_window
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq Bflow Cnext : ℝ}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter
      ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    (window : FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext) :
    let T := child.nextPacketStop
    let hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    ∃ Bg : List Space → Trace T EnergySpace,
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Bg l t)) ∧
      (∀ t : Icc (0:ℝ) T, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => flowSoundField child.flow (t,x)) ∧
      Nonempty (ClosedBackgroundSobolevPath hT (fun p : SpaceTime => (child.flow.ρ p.1 p.2)⁻¹) 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hT (Function.uncurry child.flow.v) 0) := by
  intro T hT
  obtain ⟨_time,_clock,_matrix,_cap,_normal,_amp,_coupling,_tilt,prepared⟩ := cert
  obtain ⟨_F,_F₁,_V,_V₁,_geometry,_end,_a,_profiles,_leading,_hg,_hg₀,_P,_parity,_second,_cost,
    finite,_low,_graphs,_radial,_phase⟩ := prepared
  exact finite.2.closed_background_paths_on_shorter_window hT window.2.2.2.2.2.1.le

end ChaplyginBlowup.Seed
