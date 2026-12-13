import ChaplyginBlowup.ManuscriptInverseNorm

/-! Sum the exact manuscript recurrence for the same weighted inverse,
reconstructing the velocity and acoustic pair without changing its trace. -/

noncomputable section

open Set MeasureTheory

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private theorem angular_scale_bounds {P : ℝ} (hP : 2 ≤ P) :
    1 ≤ Sobolev.angularFourierFactor ∧ Sobolev.angularFourierFactor ≤ P^5 := by
  unfold Sobolev.angularFourierFactor
  constructor
  · apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    calc
      (1:ℝ)^2 ≤ (6:ℝ)^3 := by norm_num
      _ ≤ (2*Real.pi)^3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 3
  · have h : Real.sqrt ((2*Real.pi)^3) ≤ (2:ℝ)^5 := by
      apply (Real.sqrt_le_left (by norm_num)).mpr
      calc
        (2*Real.pi)^3 ≤ (8:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
        _ ≤ ((2:ℝ)^5)^2 := by norm_num
    exact h.trans (pow_le_pow_left₀ zero_le_two hP _)

set_option maxHeartbeats 14500000 in
/-- Apply the checked finite-order steps on the same original Jacobi and
acoustic solutions. The output is the actual combined pair, with the
original acoustic initial trace and the manuscript's angular scale. -/
theorem exists_manuscriptWeightedInverseOutput_of_same_solution_steps
    {T P : ℝ} (hT : 0 < T) (hP : 2 ≤ P)
    {X v K : SpaceTime → Space} {ρ β c f : SpaceTime → ℝ} {Fjac : MassSlabL2 T ρ}
    (J : OrdinaryJacobiSolution X v ρ β Fjac) (Y : AcousticDriveSolution T hT c v f K)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    {b m : ℕ} (hbm : b ≤ m) (aBase aStep : ℕ)
    (Fext : List Space → TimeL2 T EnergySpace) (G : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (base : PhysicalInverseSpatialReadout J Y b) :
    let F := weightedInverseSourceSobolevNorm Fext
    let B (k : ℕ) := manuscriptBackgroundSobolevNorm k G Γ E
    base.manuscriptSize b ≤ P^aBase*F b →
    (∀ j, b ≤ j → j < m → ∀ prev : PhysicalInverseSpatialReadout J Y j,
      prev.manuscriptSize b ≤ P^aBase*F b →
      ∃ Q : PhysicalInverseSpatialReadout J Y (j+1),
        Q.manuscriptSize (j+1) ≤ inverseStepFactor P j ^ aStep*(F (j+1)+Q.manuscriptSize j+B (j+1)*F b)) →
    let d := max aBase (aStep+5)+7
    ∃ (top : PhysicalInverseSpatialReadout J Y m) (Z : List Space → Trace T EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
        Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
      acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
      Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
        P^(d*(m+1)^2)*Real.exp ((d:ℝ)*((m:ℝ)+1)^5)*(F m+B m*F b) := by
  intro F B hBase hStep d
  let C := Sobolev.angularFourierFactor
  let A (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ E
  obtain ⟨hC,hCP⟩ := angular_scale_bounds hP
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hF (k : ℕ) : 0 ≤ F k := weightedInverseSourceSobolevNorm_nonneg _ _
  have hSize {k : ℕ} (Q : PhysicalInverseSpatialReadout J Y k) (j : ℕ) :
      Q.sobolevSize j ≤ Q.manuscriptSize j := by
    change Q.sobolevSize j ≤ C*Q.sobolevSize j
    exact le_mul_of_one_le_left (weightedInversePhysicalSobolevNorm_nonneg hT.le j
      Q.velocity Q.acoustic Q.rate Q.displacement) hC
  have hBg (k : ℕ) : 1 ≤ A k := by
    dsimp only [A,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G (k+2)),
      norm_nonneg (spatialSobolevTraceSize Γ (k+1)),norm_nonneg (spatialSobolevTraceSize E k)]
  have hBM (k : ℕ) : A k ≤ B k ∧ B k ≤ C*A k := by
    change A k ≤ manuscriptBackgroundSobolevNorm k G Γ E ∧ manuscriptBackgroundSobolevNorm k G Γ E ≤ C*A k
    rw [manuscriptBackgroundSobolevNorm_eq]
    change A k ≤ 1+C*(A k-1) ∧ 1+C*(A k-1) ≤ C*A k
    constructor
    · have hMul := le_mul_of_one_le_left (sub_nonneg.mpr (hBg k)) hC
      linarith only [hMul]
    · linarith only [hC]
  have hBaseP : base.sobolevSize b ≤ P^aBase*F b := (hSize base b).trans hBase
  have hStepP (j : ℕ) (hbj : b ≤ j) (hjm : j < m) (prev : PhysicalInverseSpatialReadout J Y j)
      (_ : prev.sobolevSize b ≤ P^aBase*F b) :
      ∃ Q : PhysicalInverseSpatialReadout J Y (j+1),
        Q.sobolevSize (j+1) ≤ P^((aStep+5)*(j+2))*Real.exp (((aStep+5:ℕ):ℝ)*((j:ℝ)+2)^4)*
          (F (j+1)+Q.sobolevSize j+A (j+1)*F b) := by
    have hp : prev.manuscriptSize b ≤ P^aBase*F b := by
      rw [prev.manuscriptSize_eq base hbj le_rfl hc]
      exact hBase
    obtain ⟨Q,hQ⟩ := hStep j hbj hjm prev hp
    let N := inverseStepFactor P j
    have hN : P ≤ N := le_inverseStepFactor hP j
    have hN₀ : 0 ≤ N := hP₀.trans hN
    have hCN : C ≤ N^5 := hCP.trans (pow_le_pow_left₀ hP₀ hN _)
    have hCost : F (j+1)+Q.manuscriptSize j+B (j+1)*F b ≤ C*(F (j+1)+Q.sobolevSize j+A (j+1)*F b) := by
      rw [mul_add,mul_add,← mul_assoc]
      exact add_le_add
        (add_le_add (le_mul_of_one_le_left (hF _) hC) le_rfl)
        (mul_le_mul_of_nonneg_right (hBM (j+1)).2 (hF _))
    have hCost₀ : 0 ≤ F (j+1)+Q.sobolevSize j+A (j+1)*F b :=
      add_nonneg (add_nonneg (hF _) (weightedInversePhysicalSobolevNorm_nonneg hT.le j
        Q.velocity Q.acoustic Q.rate Q.displacement)) (mul_nonneg (zero_le_one.trans (hBg _)) (hF _))
    refine ⟨Q,(hSize Q (j+1)).trans (hQ.trans ?_)⟩
    calc
      _ ≤ N^aStep*(C*(F (j+1)+Q.sobolevSize j+A (j+1)*F b)) :=
        mul_le_mul_of_nonneg_left hCost (pow_nonneg hN₀ _)
      _ = (N^aStep*C)*(F (j+1)+Q.sobolevSize j+A (j+1)*F b) := by rw [mul_assoc]
      _ ≤ (N^aStep*N^5)*(F (j+1)+Q.sobolevSize j+A (j+1)*F b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCN (pow_nonneg hN₀ _)) hCost₀
      _ = _ := by rw [← pow_add,inverseStepFactor_pow]
  obtain ⟨top,Z,hZ,hRep,hInit,hNorm⟩ := exists_weightedInversePhysicalOutput_of_same_solution_steps hT hP
    J Y hc hbm aBase (aStep+5) Fext G Γ E base hBaseP hStepP
  refine ⟨top,Z,hZ,hRep,hInit,?_⟩
  let e := max aBase (aStep+5)+2
  have hFd : 0 ≤ F m+A m*F b := add_nonneg (hF _) (mul_nonneg (zero_le_one.trans (hBg _)) (hF _))
  have hFlo : F m+A m*F b ≤ F m+B m*F b :=
    add_le_add_right (mul_le_mul_of_nonneg_right (hBM m).1 (hF _)) _
  have hPow : e*(m+1)^2+5 ≤ d*(m+1)^2 := by
    have hm : 1 ≤ (m+1)^2 := by simpa only [one_pow] using pow_le_pow_left' (show 1 ≤ m+1 by omega) 2
    calc
      _ ≤ e*(m+1)^2+5*(m+1)^2 := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 5 hm) _
      _ = _ := by dsimp only [e,d]; ring
  have hExp : Real.exp ((e:ℝ)*((m:ℝ)+1)^5) ≤ Real.exp ((d:ℝ)*((m:ℝ)+1)^5) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show e ≤ d from by dsimp only [e,d]; omega)) (by positivity))
  calc
    _ ≤ C*(P^(e*(m+1)^2)*Real.exp ((e:ℝ)*((m:ℝ)+1)^5)*(F m+A m*F b)) :=
      mul_le_mul_of_nonneg_left hNorm hC₀
    _ ≤ P^5*(P^(e*(m+1)^2)*Real.exp ((e:ℝ)*((m:ℝ)+1)^5)*(F m+A m*F b)) :=
      mul_le_mul_of_nonneg_right hCP (by positivity)
    _ = P^(e*(m+1)^2+5)*Real.exp ((e:ℝ)*((m:ℝ)+1)^5)*(F m+A m*F b) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul (pow_le_pow_right₀ hP₁ hPow) hExp (Real.exp_pos _).le (by positivity))
      hFlo hFd (by positivity)

end ChaplyginBlowup.Acoustic
