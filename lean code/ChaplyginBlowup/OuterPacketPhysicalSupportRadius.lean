import ChaplyginBlowup.ExactOuterNextWindowOnCorrectedParticles
import ChaplyginBlowup.ClosedParticleSupportRadius

/-! The preceding flow's measured logarithmic distortion is paid by
the next cutoff scale. The center-fixed physical flow carries the
entire original label ball into the resulting closed physical ball. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- For a fixed distortion coefficient, one initial scale pays the
Jacobian allowance at every positive layer. -/
theorem eventually_outer_packet_distortion_cost {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ z : ℝ in atTop, ∀ j : ℕ, C*(1+Real.log (outerLayerFrequency z j)) ≤ outerFastScale z (j+1) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually (eventually_ge_atTop (2*C))] with z hz root
  intro j
  have large : z ≤ outerFastScale z j := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (le_self_pow₀ (hz.trans ih) (by decide : (2:ℕ) ≠ 0))
  let y := outerFastScale z j
  have one : 1 ≤ y := hz.trans large
  have pos : 0 < y := zero_lt_one.trans_le one
  have paid : 2*C ≤ y^(1/2:ℝ) := root.trans (Real.rpow_le_rpow (zero_le_one.trans hz) large (by norm_num))
  change C*(1+Real.log (Real.exp (y^(3/2:ℝ)))) ≤ y^2
  rw [Real.log_exp]
  calc
    _ ≤ C*(y^(3/2:ℝ)+y^(3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_rpow one (by norm_num)) le_rfl) hC
    _ = (2*C)*y^(3/2:ℝ) := by ring
    _ ≤ y^(1/2:ℝ)*y^(3/2:ℝ) := mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg pos.le _)
    _ = y^2 := by rw [← Real.rpow_add pos]; norm_num

def OuterPacketPhysicalSupportRadius {μ z : ℝ} {n : ℕ} (child : ExactOuterLayer μ z n)
    (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let y := outerFastScale z n
  let ℓ := Real.exp (-8*y)
  let A := outerShearSize z (n+1)
  let K := closedFlowJacobianSup child.nextPacketStop Φ
  let r := (ℓ/2)*K
  1 ≤ K ∧ K ≤ A ∧ 0 < r ∧
    (∀ t ∈ Icc (0:ℝ) child.nextPacketStop,
      MapsTo (Φ t) (Metric.closedBall (0:Space) (ℓ/2)) (Metric.closedBall (0:Space) r)) ∧
    Real.log r ≤ -7*y ∧ Real.log (A*r) ≤ -3*y ∧ Real.log (A^4*r) ≤ -3*y

theorem OuterParentOnNextWindow.physical_support_radius
    {μ z U R B Cnext : ℝ} {n : ℕ} {child : ExactOuterLayer μ z n} {Φ : ℝ → Space ≃ₜ Space}
    (window : OuterParentOnNextWindow child U R B Cnext Φ)
    (origin : ∀ t ∈ Icc (0:ℝ) child.nextPacketStop, Φ t 0 = 0)
    (size : 0 ≤ outerFastScale z n) (cost : B ≤ outerFastScale z n) :
    OuterPacketPhysicalSupportRadius child Φ := by
  unfold OuterPacketPhysicalSupportRadius
  intro y ℓ A K r
  obtain ⟨D,hD,logD,jac⟩ := window.distortion
  have paid : D ≤ Real.exp y := (Real.exp_log (zero_lt_one.trans_le hD)).symm.le.trans
    (Real.exp_le_exp.mpr (logD.trans cost))
  obtain ⟨one,bound,ball⟩ := closed_particle_support_radius (ℓ := ℓ) window.solves.positiveTime.le Φ
    window.initial window.forward origin (fun t x => (jac t x).1)
  have hℓ : 0 < ℓ := Real.exp_pos _
  have positive : 0 < r := mul_pos (div_pos hℓ zero_lt_two) (zero_lt_one.trans_le one)
  have kCap := bound.trans paid
  have radius : r ≤ Real.exp (-7*y) := calc
    _ ≤ ℓ*K := mul_le_mul_of_nonneg_right (half_le_self hℓ.le) (zero_le_one.trans one)
    _ ≤ ℓ*Real.exp y := mul_le_mul_of_nonneg_left kCap hℓ.le
    _ = _ := by dsimp only [ℓ]; rw [← Real.exp_add]; congr 1; ring
  have logR := Real.log_le_log positive radius
  rw [Real.log_exp] at logR
  have scale : A = Real.exp y := rfl
  refine ⟨one,kCap,positive,ball,logR,?_,?_⟩
  · rw [scale,Real.log_mul (Real.exp_pos _).ne' positive.ne',Real.log_exp]
    linarith only [logR,size]
  · rw [scale,Real.log_mul (pow_ne_zero _ (Real.exp_pos _).ne') positive.ne',Real.log_pow,Real.log_exp]
    norm_num
    linarith only [logR]

end ChaplyginBlowup.Seed
