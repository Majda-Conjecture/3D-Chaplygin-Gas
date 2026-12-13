import Mathlib.Analysis.Real.Pi.Bounds
import ChaplyginBlowup.ManuscriptFourierTimeNorm
import ChaplyginBlowup.WeightedInverseSameSolutionOutput
import ChaplyginBlowup.AcousticSourceOrderFactor

/-! Unit-scale manuscript norms for the same physical inverse readout.
The original forcing retains the normalized Sobolev convention. -/
noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz

private theorem angularFactor_one_le : 1 ≤ Sobolev.angularFourierFactor := by
  unfold Sobolev.angularFourierFactor
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  calc
    (1:ℝ)^2 ≤ (6:ℝ)^3 := by norm_num
    _ ≤ (2*Real.pi)^3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 3

private theorem angularFactor_le_two_pow : Sobolev.angularFourierFactor ≤ (2:ℝ)^5 := by
  unfold Sobolev.angularFourierFactor
  apply (Real.sqrt_le_left (by norm_num)).mpr
  calc
    (2*Real.pi)^3 ≤ (8:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) 3
    _ ≤ ((2:ℝ)^5)^2 := by norm_num

/-- The background norm in the manuscript at unit spatial scale.
Only the three Sobolev terms acquire the angular Fourier factor. -/
def manuscriptBackgroundSobolevNorm {T : ℝ} (m : ℕ)
    (G : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) : ℝ :=
  1+‖Sobolev.angularFourierFactor • spatialSobolevTraceSize G (m+2)‖+
    ‖Sobolev.angularFourierFactor • spatialSobolevTraceSize Γ (m+1)‖+
    ‖Sobolev.angularFourierFactor • spatialSobolevTraceSize E m‖

theorem manuscriptBackgroundSobolevNorm_eq {T : ℝ} (m : ℕ)
    (G : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) :
    manuscriptBackgroundSobolevNorm m G Γ E =
      1+Sobolev.angularFourierFactor*(weightedInverseBackgroundSobolevNorm m G Γ E-1) := by
  simp only [manuscriptBackgroundSobolevNorm,weightedInverseBackgroundSobolevNorm,
    norm_smul,Real.norm_of_nonneg Sobolev.angularFourierFactor_pos.le]
  ring

namespace PhysicalInverseSpatialReadout
variable {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
  {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
  {J : OrdinaryJacobiSolution X v ρ β F} {Y : AcousticDriveSolution T hT c v f K}

/-- The manuscript's unit-scale norm of this readout. Its derivative
expansion has the exact common angular Fourier normalization. -/
def manuscriptSize {m : ℕ} (Q : PhysicalInverseSpatialReadout J Y m) (k : ℕ) : ℝ :=
  Sobolev.angularFourierFactor*Q.sobolevSize k

theorem manuscriptSize_eq {k m n : ℕ}
    (P : PhysicalInverseSpatialReadout J Y m) (Q : PhysicalInverseSpatialReadout J Y n)
    (hm : k ≤ m) (hn : k ≤ n) (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0) :
    P.manuscriptSize k = Q.manuscriptSize k := by
  rw [manuscriptSize,manuscriptSize,P.sobolevSize_eq Q hm hn hc]

/-- Transfer the same zero- or fixed-base-order estimate to the manuscript norm. -/
theorem manuscriptSize_base_bound {P : ℝ} (hP : 2 ≤ P) {m : ℕ} (d : ℕ)
    (Q : PhysicalInverseSpatialReadout J Y m)
    (Fext : List Space → TimeL2 T EnergySpace)
    (h : Q.sobolevSize m ≤ P^d*weightedInverseSourceSobolevNorm Fext m) :
    Q.manuscriptSize m ≤ P^(d+5)*weightedInverseSourceSobolevNorm Fext m := by
  have hC : Sobolev.angularFourierFactor ≤ P^5 :=
    angularFactor_le_two_pow.trans (pow_le_pow_left₀ zero_le_two hP 5)
  calc
    Sobolev.angularFourierFactor*Q.sobolevSize m ≤
        Sobolev.angularFourierFactor*(P^d*weightedInverseSourceSobolevNorm Fext m) :=
      mul_le_mul_of_nonneg_left h Sobolev.angularFourierFactor_pos.le
    _ = (Sobolev.angularFourierFactor*P^d)*weightedInverseSourceSobolevNorm Fext m := by ring
    _ ≤ (P^5*P^d)*weightedInverseSourceSobolevNorm Fext m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_two.trans hP) d))
        (weightedInverseSourceSobolevNorm_nonneg Fext m)
    _ = _ := by rw [← pow_add,Nat.add_comm 5 d]

/-- Convert an established same-solution recurrence to the exact manuscript
normalization. The high background still multiplies only the original b-order
forcing; the universal exponent increases by five. -/
theorem manuscriptSize_recursion {P : ℝ} (hP : 2 ≤ P) (n b d : ℕ)
    (Q : PhysicalInverseSpatialReadout J Y (n+1))
    (Fext : List Space → TimeL2 T EnergySpace)
    (G : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (h : Q.sobolevSize (n+1) ≤ inverseStepFactor P n ^ d*
      (weightedInverseSourceSobolevNorm Fext (n+1)+Q.sobolevSize n+
        weightedInverseBackgroundSobolevNorm (n+1) G Γ E*weightedInverseSourceSobolevNorm Fext b)) :
    Q.manuscriptSize (n+1) ≤ inverseStepFactor P n ^ (d+5)*
      (weightedInverseSourceSobolevNorm Fext (n+1)+Q.manuscriptSize n+
        manuscriptBackgroundSobolevNorm (n+1) G Γ E*weightedInverseSourceSobolevNorm Fext b) := by
  let C := Sobolev.angularFourierFactor
  let N := inverseStepFactor P n
  let B := weightedInverseBackgroundSobolevNorm (n+1) G Γ E
  let S := weightedInverseSourceSobolevNorm Fext
  have hC₀ : 0 ≤ C := Sobolev.angularFourierFactor_pos.le
  have hC₁ : 1 ≤ C := angularFactor_one_le
  have hN₀ : 0 ≤ N := (zero_le_two.trans hP).trans (le_inverseStepFactor hP n)
  have hCN : C ≤ N^5 := angularFactor_le_two_pow.trans
    (pow_le_pow_left₀ zero_le_two (hP.trans (le_inverseStepFactor hP n)) 5)
  have hB : 1 ≤ B := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G (n+1+2)),
      norm_nonneg (spatialSobolevTraceSize Γ (n+1+1)),norm_nonneg (spatialSobolevTraceSize E (n+1))]
  have hU : 0 ≤ Q.sobolevSize n :=
    weightedInversePhysicalSobolevNorm_nonneg hT.le n Q.velocity Q.acoustic Q.rate Q.displacement
  have hU' : Q.sobolevSize n ≤ C*Q.sobolevSize n := le_mul_of_one_le_left hU hC₁
  have hB' : B ≤ 1+C*(B-1) := by
    have h := le_mul_of_one_le_left (sub_nonneg.mpr hB) hC₁
    linarith only [h]
  have hD : 0 ≤ S (n+1)+Q.sobolevSize n+B*S b :=
    add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _) hU)
      (mul_nonneg (zero_le_one.trans hB) (weightedInverseSourceSobolevNorm_nonneg _ _))
  have hDD : S (n+1)+Q.sobolevSize n+B*S b ≤ S (n+1)+C*Q.sobolevSize n+(1+C*(B-1))*S b :=
    add_le_add (add_le_add le_rfl hU') (mul_le_mul_of_nonneg_right hB' (weightedInverseSourceSobolevNorm_nonneg _ _))
  rw [manuscriptSize,manuscriptSize,manuscriptBackgroundSobolevNorm_eq]
  calc
    C*Q.sobolevSize (n+1) ≤ C*(N^d*(S (n+1)+Q.sobolevSize n+B*S b)) := mul_le_mul_of_nonneg_left h hC₀
    _ = (C*N^d)*(S (n+1)+Q.sobolevSize n+B*S b) := by ring
    _ ≤ (N^5*N^d)*(S (n+1)+C*Q.sobolevSize n+(1+C*(B-1))*S b) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hCN (pow_nonneg hN₀ d)) hDD hD
        (mul_nonneg (pow_nonneg hN₀ 5) (pow_nonneg hN₀ d))
    _ = _ := by rw [← pow_add,Nat.add_comm 5 d]
end PhysicalInverseSpatialReadout
end ChaplyginBlowup.Acoustic
