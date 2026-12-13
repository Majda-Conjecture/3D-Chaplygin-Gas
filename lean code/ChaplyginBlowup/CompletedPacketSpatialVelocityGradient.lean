import ChaplyginBlowup.FinitePhaseGraphSpatialGradient
import ChaplyginBlowup.CompletedProfileVelocitySliceGradients

/-! The velocity Jacobian of the actual finite sum on a closed physical
slice, with its fast rank-one matrix evaluated at the same point. -/

noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

set_option maxHeartbeats 8000000 in
theorem ClosedSoundProfilePrefix.spatial_velocity_gradient_remainder
    {T w R Peak freq M : ℝ} {N : ℕ} {X normal a v : SpaceTime → Space} {K : Set Space}
    {φ c : SpaceTime → ℝ} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hN : 1 ≤ N) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (amplitude : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (t : Icc (0:ℝ) T) (x : Space) :
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let B := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Z (z : SpaceTime) := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let ψ (y : Space) := φ (t,y)
    let m := fderiv ℝ ψ x
    let A := deriv f (freq*ψ x) • a (t,x)
    DifferentiableAt ℝ (fun y => v (t,y)) x → DifferentiableAt ℝ ψ x →
    DifferentiableAt ℝ f (freq*ψ x) → ‖m‖ ≤ M →
    ‖fderiv ℝ (fun y => (Z (t,y)).fst) x-fderiv ℝ (fun y => v (t,y)) x-m.smulRight A‖ ≤
      (4*B+((Finset.Icc 2 N).card:ℝ)*((4*B)*(1+M)))*freq⁻¹ := by
  classical
  intro Bword B V Z ψ m A dv dψ df hm
  let W (i : ℕ) (z : Space × ℝ) := (V i ((t,z.1),z.2)).fst
  let G (y : Space) := (y,freq*ψ y)
  let β := freq*ψ x
  have terms (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
      DifferentiableAt ℝ (W i) (G x) ∧ ‖fderiv ℝ (W i) (G x)‖ ≤ 4*B :=
    P.velocity_slice_gradient_caps hT hPeak amplitude i hi t (G x)
  have one : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  have angular (θ : ℝ) : W 1 (x,θ) = f θ • a (t,x) := by
    dsimp only [W,V]
    rw [P.mean_first_zero,P.first_eq]
    simp
  have angleLine : HasDerivAt (fun θ : ℝ => (x,θ)) (0,1) β :=
    (hasDerivAt_const β x).prodMk (hasDerivAt_id β)
  have trueAngle : fderiv ℝ (W 1) (G x) (0,1) = A := by
    have physical : HasDerivAt (fun θ => W 1 (x,θ)) (fderiv ℝ (W 1) (G x) (0,1)) β :=
      (terms 1 one).1.hasFDerivAt.comp_hasDerivAt β angleLine
    have profile : HasDerivAt (fun θ => W 1 (x,θ)) A β := by
      simpa only [angular] using df.hasDerivAt.smul_const (a (t,x))
    exact physical.deriv.symm.trans profile.deriv
  let U (y : Space) := ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • W i (G y)
  have dG : DifferentiableAt ℝ G x := differentiableAt_id.prodMk (dψ.const_smul freq)
  have dU : DifferentiableAt ℝ U x := DifferentiableAt.fun_sum fun i hi =>
    (((terms i hi).1.comp x dG).const_smul ((freq⁻¹)^i))
  have identity : (fun y => (Z (t,y)).fst) = (fun y => v (t,y))+U := by
    funext y
    simp only [Z,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,U,W,Pi.add_apply]
    rfl
  have finite := finite_phaseGraph_spatial_gradient_remainder hN hf W x dψ hm terms
  change ‖fderiv ℝ U x-m.smulRight (fderiv ℝ (W 1) (G x) (0,1))‖ ≤ _ at finite
  rw [trueAngle] at finite
  rw [identity,fderiv_add dv dU,add_sub_cancel_left]
  exact finite

end ChaplyginBlowup.Acoustic
