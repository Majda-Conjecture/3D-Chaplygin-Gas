import ChaplyginBlowup.WeightedInversePhysicalNormCoherence
import ChaplyginBlowup.WeightedInversePhysicalOutput

/-! The finite-order estimates apply to one physical inverse. Identity
of the represented fields makes the Sobolev norms independent of the
finite-order construction, including at the preceding order. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

structure PhysicalInverseSpatialReadout
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    (J : OrdinaryJacobiSolution X v ρ β F) (A : AcousticDriveSolution T hT c v f K)
    (m : ℕ) where
  velocity : List Space → Trace T SpatialL2
  acoustic : List Space → Trace T EnergySpace
  rate : List Space → spaceFirstL2 T
  displacement : List Space → spaceFirstL2 T
  velocity_spatial : ∀ t, HasSpatialWeakDerivativesTo m (fun l => velocity l t)
  acoustic_spatial : ∀ t, HasSpatialWeakDerivativesTo m (fun l => acoustic l t)
  rate_spatial : HasSpatialWeakDerivativesTo m rate
  displacement_spatial : HasSpatialWeakDerivativesTo m displacement
  velocity_ae : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, traceToLp hT.le (velocity []) t x = J.velocity (t,x)
  acoustic_rep : ∀ t : Icc (0:ℝ) T, (A.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
    energyPairMap (((c (t,x))^2)⁻¹*(acoustic [] t x).fst,(acoustic [] t x).snd)
  kinematics_ae : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
    (slabSpatialSlices T).symm (rate []) t x =
      J.kinematics.Dξ (t,x)-relativeMassResidual ρ v (t,x) • J.kinematics.ξ (t,x) ∧
    (slabSpatialSlices T).symm (displacement []) t x = J.kinematics.ξ (t,x)

namespace PhysicalInverseSpatialReadout

variable {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
  {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
  {J : OrdinaryJacobiSolution X v ρ β F} {A : AcousticDriveSolution T hT c v f K}

def sobolevSize {m : ℕ} (Q : PhysicalInverseSpatialReadout J A m) (k : ℕ) : ℝ :=
  weightedInversePhysicalSobolevNorm k
    (∫ t, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space) ∂timeMeasure T)
    Q.velocity Q.acoustic Q.rate Q.displacement

theorem sobolevSize_eq {k m n : ℕ}
    (P : PhysicalInverseSpatialReadout J A m) (Q : PhysicalInverseSpatialReadout J A n)
    (hm : k ≤ m) (hn : k ≤ n) (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0) :
    P.sobolevSize k = Q.sobolevSize k :=
  J.weightedInversePhysicalSobolevNorm_eq_at_common_order hT hm hn A hc P.velocity_spatial
    Q.velocity_spatial P.acoustic_spatial Q.acoustic_spatial P.rate_spatial Q.rate_spatial
    P.displacement_spatial Q.displacement_spatial P.velocity_ae Q.velocity_ae
    P.acoustic_rep Q.acoustic_rep P.kinematics_ae Q.kinematics_ae

theorem scalar_initial_zero {m : ℕ} (Q : PhysicalInverseSpatialReadout J A m)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0) :
    acousticScalarL2 (Q.acoustic [] (leftEndpoint hT.le)) = 0 := by
  let t := leftEndpoint hT.le
  have hA : A.energyTrace t = 0 := A.zero_trace
  have hRep := Q.acoustic_rep t
  rw [hA] at hRep
  apply Lp.ext
  filter_upwards [acousticScalarL2_ae (Q.acoustic [] t),hRep,
    Lp.coeFn_zero (μ := (volume : Measure Space)) (E := AcousticFibre) (p := 2),
    Lp.coeFn_zero (μ := (volume : Measure Space)) (E := ℝ) (p := 2)] with x hP hR hZero hZeroScalar
  rw [hP,hZeroScalar]
  have h := congrArg (fun w : AcousticFibre => w.fst) (hZero.symm.trans hR)
  change 0 = ((c (t,x))^2)⁻¹*(Q.acoustic [] t x).fst at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (pow_ne_zero 2 (hc t x)))

end PhysicalInverseSpatialReadout

set_option maxHeartbeats 14700000 in
theorem exists_weightedInversePhysicalOutput_of_same_solution_steps
    {T P : ℝ} (hT : 0 < T) (hP : 2 ≤ P)
    {X v K : SpaceTime → Space} {ρ β c f : SpaceTime → ℝ} {Fjac : MassSlabL2 T ρ}
    (J : OrdinaryJacobiSolution X v ρ β Fjac) (A : AcousticDriveSolution T hT c v f K)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    {b m : ℕ} (hbm : b ≤ m) (aBase aStep : ℕ)
    (Fext : List Space → TimeL2 T EnergySpace) (G : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (base : PhysicalInverseSpatialReadout J A b) :
    let F := weightedInverseSourceSobolevNorm Fext
    let B (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ E
    base.sobolevSize b ≤ P^aBase*F b →
    (∀ j, b ≤ j → j < m → ∀ prev : PhysicalInverseSpatialReadout J A j,
      prev.sobolevSize b ≤ P^aBase*F b →
      ∃ Q : PhysicalInverseSpatialReadout J A (j+1),
        Q.sobolevSize (j+1) ≤ P^(aStep*(j+2))*Real.exp ((aStep:ℝ)*((j:ℝ)+2)^4)*
          (F (j+1)+Q.sobolevSize j+B (j+1)*F b)) →
    let d := max aBase aStep+2
    ∃ (top : PhysicalInverseSpatialReadout J A m) (Z : List Space → Trace T EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
        Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
      acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
      ‖spatialSobolevTraceSize Z m‖ ≤ P^(d*(m+1)^2)*Real.exp ((d:ℝ)*((m:ℝ)+1)^5)*(F m+B m*F b) := by
  intro F B hBase hStep d
  have hBaseAt {k : ℕ} (hk : b ≤ k) (Q : PhysicalInverseSpatialReadout J A k) :
      Q.sobolevSize b ≤ P^aBase*F b := by
    rw [Q.sobolevSize_eq base hk le_rfl hc]
    exact hBase
  have hReadout (k : ℕ) : b ≤ k → k ≤ m → Nonempty (PhysicalInverseSpatialReadout J A k) := by
    induction k with
    | zero =>
      intro hb0 _
      have he : b = 0 := Nat.eq_zero_of_le_zero hb0
      exact ⟨he ▸ base⟩
    | succ j ih =>
      intro hb' hjm
      by_cases he : b = j+1
      · exact ⟨he ▸ base⟩
      · have hbj : b ≤ j := by omega
        have hjm' : j < m := hjm
        obtain ⟨prev⟩ := ih hbj hjm'.le
        obtain ⟨next,_⟩ := hStep j hbj hjm' prev (hBaseAt hbj prev)
        exact ⟨next⟩
  obtain ⟨top⟩ := hReadout m hbm le_rfl
  have hStepTop (j : ℕ) (hbj : b ≤ j) (hjm : j < m) :
      top.sobolevSize (j+1) ≤ P^(aStep*(j+2))*Real.exp ((aStep:ℝ)*((j:ℝ)+2)^4)*
        (F (j+1)+top.sobolevSize j+B (j+1)*F b) := by
    obtain ⟨prev⟩ := hReadout j hbj hjm.le
    obtain ⟨Q,hQ⟩ := hStep j hbj hjm prev (hBaseAt hbj prev)
    rw [top.sobolevSize_eq Q hjm le_rfl hc,
      top.sobolevSize_eq Q hjm.le (Nat.le_succ j) hc]
    exact hQ
  obtain ⟨Z,hZ,hRep,hInitial,hBound⟩ :=
    exists_weightedInversePhysicalOutput_of_recursion hT hP hbm aBase aStep Fext G
      (relativeMassResidual ρ v) Γ E top.velocity top.acoustic top.rate top.displacement
      top.velocity_spatial top.acoustic_spatial (hBaseAt hbm top) hStepTop
  exact ⟨top,Z,hZ,hRep,hInitial.trans (top.scalar_initial_zero hc),hBound⟩

end ChaplyginBlowup.Acoustic
