import ChaplyginBlowup.AcousticFinitePressureCoherence
import ChaplyginBlowup.AcousticFiniteDensityCommutatorFromBackground

/-! The actual current pressure density remainder is estimated using
only predecessor derivatives of the same original raw source and pressure.
The high background factor still multiplies the fixed low predecessor norm. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev

/-- Transfer the finite background estimate to the actual current pressure
source without assuming its current-order pressure norm. The exponent is
chosen before all current solution, time and background data. -/
theorem exists_pressureDensityRemainder_bound_of_predecessor
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {m k : ℕ}, b < m → m ≤ k+1 →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    (∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (H : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      {κ κ' : ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {ρ' : ℝ → Space → ℝ} {hρ' : ∀ t, MemLp (ρ' t) ∞ (volume : Measure Space)}
      {H' : ∀ l : List Space, l.length ≤ k → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ' z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {F F' : spaceFirstL2 T}
      (Y : AcousticFinitePressureSpatialData T m κ ρ hρ H S F)
      (Z : AcousticFinitePressureSpatialData T k κ' ρ' hρ' H' S F'),
    Y.raw [] = Z.raw [] →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), Γ [] t x = γ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^b*B b ≤ P^a₀ →
    ∀ hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T),
    let A := piolaSlabMultiplierTo m H
    let V (l : List Space) := Y.raw l-Y.gradient l
    let R (j : ℕ) := labelTimeSobolevNorm Z.raw j+labelTimeSobolevNorm Z.gradient j
    ∀ i : Fin m → Fin 3, let l := (List.ofFn i).map axis
      ‖spaceFirstSlabMultiplier hInv (spatialWeakCommutator A V l)‖ ≤
        P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^4)*(R (m-1)+B m*R b) := by
  obtain ⟨d,hBound⟩ := exists_densityCommutator_bound_of_finite_background b a₀ hb
  refine ⟨d,?_⟩
  intro T P hP m k hbm hmk c γ v ρ hRange H κ κ' hρ ρ' hρ' H' S F F' Y Z hRaw
    G Γ E hG hΓ hG₀ hΓ₀ hv hc hγ B hLow hInv A V R i l
  have hComm := Y.commutator_eq_of_predecessor Z hRaw A l
    (by simpa only [l,List.length_map,List.length_ofFn] using (le_refl m))
    (by simpa only [l,List.length_map,List.length_ofFn] using hmk)
  change ‖spaceFirstSlabMultiplier hInv (spatialWeakCommutator A
    (fun j => Y.raw j-Y.gradient j) l)‖ ≤ _
  rw [hComm]
  exact hBound hP hbm c γ v hRange H Z.raw Z.gradient
    (fun j e hj => Z.raw_spatial j e (by omega))
    (fun j e hj => Z.gradient_spatial j e (by omega))
    G Γ E hG hΓ hG₀ hΓ₀ hv hc hγ hLow hInv i

end ChaplyginBlowup.Acoustic
