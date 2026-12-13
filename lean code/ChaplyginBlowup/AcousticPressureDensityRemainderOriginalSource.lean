import ChaplyginBlowup.AcousticPressureBoundsOnOriginalOrderedData
import ChaplyginBlowup.AcousticPressureDensityRemainderFromPredecessor
import ChaplyginBlowup.AcousticFinitePressureJoin
import ChaplyginBlowup.WeightedInverseOrderBudget
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Control the actual current pressure density remainder using the original
external source and the predecessor norm of the same solution. The fixed-low
pressure budget is supplied by the pressure estimate, not assumed. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev Variational

private theorem pressureRemainder_growth {P C Rhi Rlo D B S : ℝ} {a j : ℕ}
    (hP : 2 ≤ P) (hD : 0 ≤ D) (hB : 0 ≤ B) (hBS : B*S ≤ D) :
    let A := P^(a*(j+2))*Real.exp ((a:ℝ)*((j:ℝ)+2)^4)
    C ≤ A*(Rhi+B*Rlo) → Rhi ≤ 2*A*D → Rlo ≤ 2*A*S →
    C ≤ P^((2*a+2)*(j+2))*Real.exp (((2*a+2:ℕ):ℝ)*((j:ℝ)+2)^4)*D := by
  intro A hC hHi hLo
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hP₀ _) (Real.exp_nonneg _)
  have hFour : (4:ℝ) ≤ P^(2*(j+2)) := calc
    _ = (2:ℝ)^2 := by norm_num
    _ ≤ P^2 := pow_le_pow_left₀ zero_le_two hP _
    _ ≤ _ := pow_le_pow_right₀ (one_le_two.trans hP) (by omega)
  have hPower : A^2 = P^((2*a)*(j+2))*Real.exp ((2*(a:ℝ))*((j:ℝ)+2)^4) := by
    dsimp only [A]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      push_cast
      ring
  have hEnvelope : 4*A^2 ≤ P^((2*a+2)*(j+2))*Real.exp (((2*a+2:ℕ):ℝ)*((j:ℝ)+2)^4) := calc
    _ ≤ P^(2*(j+2))*A^2 := mul_le_mul_of_nonneg_right hFour (sq_nonneg _)
    _ = P^((2*a+2)*(j+2))*Real.exp ((2*(a:ℝ))*((j:ℝ)+2)^4) := by
      rw [hPower,show (2*a+2)*(j+2) = 2*(j+2)+(2*a)*(j+2) by ring,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      push_cast
      nlinarith only [pow_nonneg (show 0 ≤ (j:ℝ)+2 by positivity) 4])) (pow_nonneg hP₀ _)
  calc
    C ≤ A*(Rhi+B*Rlo) := hC
    _ ≤ A*(2*A*D+B*(2*A*S)) := mul_le_mul_of_nonneg_left
      (add_le_add hHi (mul_le_mul_of_nonneg_left hLo hB)) hA
    _ = A*(2*A*D+2*A*(B*S)) := by ring
    _ ≤ A*(2*A*D+2*A*D) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBS (mul_nonneg zero_le_two hA))) hA
    _ = 4*A^2*D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hEnvelope hD

set_option maxHeartbeats 6000000 in
/-- The actual current pressure density commutator is controlled by the original
current external source, the predecessor norm of the same solution, and one
high background norm times the fixed-low original external source. The
constant is chosen before the current order and all solution data. -/
theorem PhysicalInverseSpatialReadout.exists_pressureDensityRemainder_bound_from_original_source
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
    ∀ {X v F K : SpaceTime → Space} {c β f f' : SpaceTime → ℝ}
      {Fjac : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β Fjac)
      (Y : AcousticDriveSolution T hT c v f' K)
      (base : PhysicalInverseSpatialReadout J Y b)
      (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let γ := relativeMassResidual (fun z => (c z)⁻¹) v
    (∀ (t : I) x, c (t,x) ∈ Icc (P^a₀)⁻¹ (P^a₀)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    ∀ src : List Space → TimeL2 T EnergySpace,
    HasTimeL2SpatialWeakDerivativesTo (n+1) src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let S := weightedInverseSourceSobolevNorm src
    base.sobolevSize b ≤ P^a₀*S b →
    let H (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    ∀ {κ : ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {Hp : ∀ l : List Space, l.length ≤ n+1 → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {rawBase : spaceFirstL2 T}
      (Yp : AcousticFinitePressureSpatialData T (n+1) κ ρ hρ Hp Y.source rawBase),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x)) →
    ∀ hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T),
    let M := piolaSlabMultiplierTo (n+1) Hp
    let V (l : List Space) := Yp.raw l-Yp.gradient l
    ∀ i : Fin (n+1) → Fin 3, let l := (List.ofFn i).map axis
      ‖spaceFirstSlabMultiplier hInv (spatialWeakCommutator M V l)‖ ≤
        P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4)*
          (S (n+1)+prev.sobolevSize n+B (n+1)*S b) := by
  obtain ⟨dP,dFixed,hPressure⟩ :=
    PhysicalInverseSpatialReadout.exists_pressureBounds_on_original_ordered_data A b a₀ hb
  obtain ⟨dD,hDensity⟩ := exists_pressureDensityRemainder_bound_of_predecessor b a₀ hb
  let aC := max (max dP dFixed) ((a₀+1)*dD)
  refine ⟨2*aC+2,?_⟩
  intro T a R P hT hR hP ha hTs n hbn X v F K c β f f' Fjac J Y base prev
    I τ ρ γ hRange hc hv hγ G Γ E hG hΓ hG₀ hΓ₀ B hLow src hSrc hSrc₀ S hBase H
    κ hρ Hp rawBase Yp hRaw hInv M V i l
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  let Q := P^(a₀+1)
  have hPQ : P ≤ Q := by
    simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ a₀+1 by omega)
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hPA : P^a₀ ≤ Q := pow_le_pow_right₀ hP₁ (Nat.le_succ a₀)
  have hPow : P^a₀ ≤ Q^a₀ := pow_le_pow_left₀ hPpos.le hPQ _
  have hRangeQ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (x : Space) : c (t,x) ∈ Icc Q⁻¹ Q :=
    ⟨(inv_le_inv₀ (zero_lt_two.trans_le hQ) (pow_pos hPpos _)).mpr hPA |>.trans (hRange ⟨t,ht⟩ x).1,
      (hRange ⟨t,ht⟩ x).2.trans hPA⟩
  have hB (k : ℕ) : 0 ≤ B k := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hS (k : ℕ) : 0 ≤ S k := weightedInverseSourceSobolevNorm_nonneg src k
  have hPrev : 0 ≤ prev.sobolevSize n :=
    weightedInversePhysicalSobolevNorm_nonneg hT.le n prev.velocity prev.acoustic prev.rate prev.displacement
  have hLowQ : (3:ℝ)^b*B b ≤ Q^a₀ := calc
    _ ≤ (3:ℝ)^(b+3)*B (b+2) := mul_le_mul
      (pow_le_pow_right₀ (by norm_num) (by omega))
      (weightedInverseBackgroundSobolevNorm_monotone G Γ E (by omega)) (hB b) (by positivity)
    _ ≤ P^a₀ := hLow
    _ ≤ Q^a₀ := hPow
  have hPr := hPressure hT hR hP ha hTs hbn (Nat.le_succ n) J Y base prev
    hRange hc hv hγ G Γ E hG hΓ hG₀ hΓ₀ hLow src (hSrc.mono (Nat.le_succ n)) hSrc₀ hBase
    (Filter.EventuallyEq.refl _ _) Yp hRaw
  let Z := Yp.restrictOrder (Nat.le_succ n)
  have hDen := hDensity hQ (show b < n+1 by omega) (le_refl (n+1)) c γ v hRangeQ Hp
    Yp Z rfl G Γ E
    (fun t j e hj => hG t j e (by omega))
    (fun t j e hj => hΓ t j e (by omega)) hG₀ hΓ₀ hv hc hγ hLowQ hInv i
  let env := P^(aC*(n+2))*Real.exp ((aC:ℝ)*((n:ℝ)+2)^4)
  let D := S (n+1)+prev.sobolevSize n+B (n+1)*S b
  let Rnorm (k : ℕ) := labelTimeSobolevNorm Yp.raw k+labelTimeSobolevNorm Yp.gradient k
  have hD : 0 ≤ D := add_nonneg (add_nonneg (hS _) hPrev) (mul_nonneg (hB _) (hS _))
  have hDold : 0 ≤ S n+prev.sobolevSize n+B (n+1)*S b :=
    add_nonneg (add_nonneg (hS _) hPrev) (mul_nonneg (hB _) (hS _))
  have hDle : S n+prev.sobolevSize n+B (n+1)*S b ≤ D :=
    add_le_add (add_le_add (weightedInverseSourceSobolevNorm_monotone src (Nat.le_succ n)) le_rfl) le_rfl
  have hdP : dP ≤ aC := (le_max_left _ _).trans (le_max_left _ _)
  have hdFixed : dFixed ≤ aC := (le_max_right _ _).trans (le_max_left _ _)
  have hdD' : (a₀+1)*dD ≤ aC := le_max_right _ _
  have hdDsmall : dD ≤ (a₀+1)*dD := by
    simpa only [one_mul] using Nat.mul_le_mul_right dD (show 1 ≤ a₀+1 by omega)
  have hdD : dD ≤ aC := hdDsmall.trans hdD'
  have hEnv : 0 ≤ env := mul_nonneg (pow_nonneg hPpos.le _) (Real.exp_nonneg _)
  have hQCoef : Q^(dD*(n+1+1))*Real.exp ((dD:ℝ)*(((n+1:ℕ):ℝ)+1)^4) ≤ env := by
    have hPower : Q^(dD*(n+1+1)) = P^(((a₀+1)*dD)*(n+2)) := by
      dsimp only [Q]
      rw [← pow_mul]
      congr 1
      ring
    rw [hPower]
    apply mul_le_mul
    · exact pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hdD')
    · apply Real.exp_le_exp.mpr
      push_cast
      rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdD) (by positivity)
    · exact Real.exp_nonneg _
    · exact pow_nonneg hPpos.le _
  have hPCoef : P^(dP*(n+2))*Real.exp ((dP:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3))) ≤ env := by
    have hExp := weightedInverse_loss_le_fourthPower (x := (n:ℝ)+2) (A := (dP:ℝ)) (B := 0)
      (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (Nat.cast_nonneg _) le_rfl
    have hExp' : Real.exp ((dP:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3))) ≤
        Real.exp ((dP:ℝ)*((n:ℝ)+2)^4) := by
      simpa only [zero_mul,add_zero,mul_assoc,show (n:ℝ)+2+1 = (n:ℝ)+3 by ring] using hExp
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hdP))
      (hExp'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdP)
        (by positivity)))) (Real.exp_nonneg _) (pow_nonneg hPpos.le _)
  have hFixed : P^dFixed ≤ env :=
    (pow_le_pow_right₀ hP₁ (hdFixed.trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left aC (show 1 ≤ n+2 by omega)))).trans
      (le_mul_of_one_le_right (pow_nonneg hPpos.le _) (Real.one_le_exp (by positivity)))
  have hHi : Rnorm n ≤ 2*env*D := calc
    _ ≤ 2*(P^(dP*(n+2))*Real.exp ((dP:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)))*
        (S n+prev.sobolevSize n+B (n+1)*S b)) := by
      simpa only [two_mul] using add_le_add hPr.2.1 hPr.2.2
    _ ≤ 2*(env*D) := mul_le_mul_of_nonneg_left (mul_le_mul hPCoef hDle hDold hEnv) zero_le_two
    _ = _ := by ring
  have hLo : Rnorm b ≤ 2*env*S b := calc
    _ ≤ 2*(P^dFixed*S b) := by simpa only [two_mul] using add_le_add hPr.1.1 hPr.1.2
    _ ≤ 2*(env*S b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFixed (hS b)) zero_le_two
    _ = _ := by ring
  have hRnonneg (k : ℕ) : 0 ≤ Rnorm k :=
    add_nonneg (labelTimeSobolevNorm_nonneg _ _) (labelTimeSobolevNorm_nonneg _ _)
  have hC : ‖spaceFirstSlabMultiplier hInv (spatialWeakCommutator M V l)‖ ≤
      env*(Rnorm n+B (n+1)*Rnorm b) := by
    have hDen' : ‖spaceFirstSlabMultiplier hInv (spatialWeakCommutator M V l)‖ ≤
        Q^(dD*(n+1+1))*Real.exp ((dD:ℝ)*(((n+1:ℕ):ℝ)+1)^4)*(Rnorm n+B (n+1)*Rnorm b) := by
      simpa only [Nat.add_sub_cancel,Z,AcousticFinitePressureSpatialData.restrictOrder] using hDen
    exact hDen'.trans (mul_le_mul_of_nonneg_right hQCoef
      (add_nonneg (hRnonneg _) (mul_nonneg (hB _) (hRnonneg _))))
  exact pressureRemainder_growth hP hD (hB (n+1))
    (le_add_of_nonneg_left (add_nonneg (hS _) hPrev)) hC hHi hLo

end ChaplyginBlowup.Acoustic
