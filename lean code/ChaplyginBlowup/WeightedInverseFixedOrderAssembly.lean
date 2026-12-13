import ChaplyginBlowup.WeightedInverseSameSolutionOutput

/-! Fixed-order assembly and induction on the same original solution,
with a constant exponent at each step through the fixed base order. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic.PhysicalInverseSpatialReadout

open Helmholtz TimeSobolev

variable {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
  {ρ β c f : SpaceTime → ℝ} {Fjac : MassSlabL2 T ρ}
  {J : OrdinaryJacobiSolution X v ρ β Fjac}
  {Y : AcousticDriveSolution T hT c v f K}

/-- Combine the fixed-order velocity and acoustic bounds, using the
same predecessor norm for the original Jacobi and acoustic fields. -/
theorem sobolevSize_fixed_step_of_component_bounds {P : ℝ} (hP : 2 ≤ P)
    {n dVelocity dAcoustic : ℕ} (prev : PhysicalInverseSpatialReadout J Y n)
    (top : PhysicalInverseSpatialReadout J Y (n+1))
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (F : List Space → TimeL2 T EnergySpace) :
    let m := n+1
    let S := weightedInverseSourceSobolevNorm F
    let r := ∫ t, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞
      (volume : Measure Space) ∂timeMeasure T
    let V := ‖spatialSobolevTraceSize top.velocity m‖+labelTimeSobolevNorm top.rate m+
      (Real.pi/T*Real.exp (-r/2))*labelTimeSobolevNorm top.displacement m
    let D := S m+prev.sobolevSize n
    V ≤ P^dVelocity*D →
    ‖spatialSobolevTraceSize top.acoustic m‖ ≤ P^dAcoustic*(D+V) →
    top.sobolevSize m ≤ P^(dVelocity+dAcoustic+2)*(S m+top.sobolevSize n) := by
  intro m S r V D hVel hAc
  rw [top.sobolevSize_eq prev (Nat.le_succ n) le_rfl hc]
  change top.sobolevSize m ≤ P^(dVelocity+dAcoustic+2)*D
  have hD : 0 ≤ D := add_nonneg (weightedInverseSourceSobolevNorm_nonneg F m)
    (weightedInversePhysicalSobolevNorm_nonneg hT.le n _ _ _ _)
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  let d := dVelocity+dAcoustic
  let M := P^d*D
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg hP₀ _) hD
  have hV : V ≤ M := hVel.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hP₁ (Nat.le_add_right dVelocity dAcoustic)) hD)
  have hProduct : P^dAcoustic*(P^dVelocity*D) = M := by
    dsimp only [M,d]
    rw [pow_add]
    ring
  have hA : ‖spatialSobolevTraceSize top.acoustic m‖ ≤ M+M := calc
    _ ≤ P^dAcoustic*(D+P^dVelocity*D) := hAc.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hVel) (pow_nonneg hP₀ _))
    _ = P^dAcoustic*D+M := by rw [mul_add,hProduct]
    _ ≤ M+M := add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hP₁ (Nat.le_add_left dAcoustic dVelocity)) hD) le_rfl
  have h3 : (3:ℝ) ≤ P^2 :=
    (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)
  calc
    top.sobolevSize m ≤ V+‖spatialSobolevTraceSize top.acoustic m‖ := by
      unfold sobolevSize weightedInversePhysicalSobolevNorm
      dsimp only [V,r]
      linarith only [norm_coupledSobolevTraceSize_le m top.velocity top.acoustic]
    _ ≤ M+(M+M) := add_le_add hV hA
    _ = 3*M := by ring
    _ ≤ P^2*M := mul_le_mul_of_nonneg_right h3 hM
    _ = P^(dVelocity+dAcoustic+2)*D := by
      dsimp only [M,d]
      rw [pow_add P (dVelocity+dAcoustic) 2]
      ring

/-- Starting from the common order-zero solution, the fixed bound is
propagated through all orders up to `b`. Each step uses a readout of the
same physical solution in its predecessor term. -/
theorem exists_fixed_readout_of_same_solution_steps {P : ℝ} (hP : 2 ≤ P)
    (b dZero dStep : ℕ) (F : List Space → TimeL2 T EnergySpace)
    (zero : PhysicalInverseSpatialReadout J Y 0)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0) :
    let S := weightedInverseSourceSobolevNorm F
    zero.sobolevSize 0 ≤ P^dZero*S 0 →
    (∀ n < b, ∀ _prev : PhysicalInverseSpatialReadout J Y n,
      ∃ Q : PhysicalInverseSpatialReadout J Y (n+1),
        Q.sobolevSize (n+1) ≤ P^dStep*(S (n+1)+Q.sobolevSize n)) →
    ∃ Q : PhysicalInverseSpatialReadout J Y b, Q.sobolevSize b ≤ P^(dZero+(dStep+1)*b)*S b := by
  intro S hZero hStep
  have hPow (k : ℕ) : 1 ≤ P^k := one_le_pow₀ (one_le_two.trans hP)
  have hAt (k : ℕ) (hk : k ≤ b) :
      ∃ Q : PhysicalInverseSpatialReadout J Y k, Q.sobolevSize k ≤ P^(dZero+(dStep+1)*k)*S k := by
    induction k with
    | zero => exact ⟨zero,by simpa only [Nat.mul_zero,Nat.add_zero] using hZero⟩
    | succ n ih =>
      obtain ⟨prev,hPrev⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Q,hQ⟩ := hStep n hk prev
      refine ⟨Q,?_⟩
      rw [Q.sobolevSize_eq prev (Nat.le_succ n) le_rfl hc] at hQ
      let C := P^(dZero+(dStep+1)*n)
      have hC : 1 ≤ C := hPow _
      have hS : 0 ≤ S (n+1) := weightedInverseSourceSobolevNorm_nonneg F (n+1)
      have hMono : S n ≤ S (n+1) := weightedInverseSourceSobolevNorm_monotone F (Nat.le_succ n)
      have hP₀ := zero_le_two.trans hP
      have hInner : S (n+1)+prev.sobolevSize n ≤ P*C*S (n+1) := calc
        _ ≤ C*S (n+1)+C*S (n+1) := add_le_add
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hS)
          (hPrev.trans (mul_le_mul_of_nonneg_left hMono (zero_le_one.trans hC)))
        _ = 2*C*S (n+1) := by ring
        _ ≤ P*C*S (n+1) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hP (zero_le_one.trans hC)) hS
      calc
        Q.sobolevSize (n+1) ≤ P^dStep*(P*C*S (n+1)) :=
          hQ.trans (mul_le_mul_of_nonneg_left hInner (pow_nonneg hP₀ _))
        _ = P^(dZero+(dStep+1)*(n+1))*S (n+1) := by
          have he : dZero+(dStep+1)*(n+1) = (dStep+1)+(dZero+(dStep+1)*n) := by
            rw [Nat.mul_succ]
            omega
          rw [he,pow_add,pow_succ P dStep]
          dsimp only [C]
          ring
  exact hAt b le_rfl

end ChaplyginBlowup.Acoustic.PhysicalInverseSpatialReadout
