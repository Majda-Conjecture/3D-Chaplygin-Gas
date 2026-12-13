import ChaplyginBlowup.AcousticPressureDensityRemainderOriginalSource
import ChaplyginBlowup.AcousticOriginalResidualIdentity

/-! The pressure predecessor estimate in exactly the scalar convention
and coordinate-word indexing of the original acoustic energy theorem. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 8500000 in
/-- Read the density cost in the differentiated acoustic energy from the
actual ordered pressure of `Y` and the predecessor of the same `(J,Y)`.
The pressure values use the original source and the same `J.velocity`. -/
theorem PhysicalInverseSpatialReadout.exists_pressureDensityBudget_for_original_acousticEnergy
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
    ∀ {X v F K : SpaceTime → Space} {c β f f' : SpaceTime → ℝ}
      {Fjac : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β Fjac)
      (Y : AcousticDriveSolution T hT c v f' K)
      (base : PhysicalInverseSpatialReadout J Y b) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let m := n+1
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    (∀ (s : I) x, c (s,x) ∈ Icc (P^a₀)⁻¹ (P^a₀)) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ s, HasSpatialWeakDerivativesTo (max (n+3) (b+4)) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (max (n+2) (b+3)) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    let ℬ (j : ℕ) := weightedInverseBackgroundSobolevNorm j B Γ E
    (3:ℝ)^(b+3)*ℬ (b+2) ≤ P^a₀ →
    ∀ src : List Space → TimeL2 T EnergySpace,
    HasTimeL2SpatialWeakDerivativesTo m src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let S := weightedInverseSourceSobolevNorm src
    base.sobolevSize b ≤ P^a₀*S b →
    ∀ {κ : ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {Hp : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {rawBase : spaceFirstL2 T} (D : AcousticFinitePressureSpatialData T m κ ρ hρ Hp Y.source rawBase),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (D.raw []) t x =
      weightedPressureBase a R v J.velocity F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) →
    ∀ hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T),
    let w (i : Fin m → Fin 3) := List.ofFn fun j => axis (i j)
    let Cρ := P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^4)*(S m+prev.sobolevSize n+ℬ m*S b)
    0 ≤ Cρ ∧ ∀ i, ‖spaceFirstSlabMultiplier hInv
      (spatialWeakCommutator (piolaSlabMultiplierTo m Hp) (fun j => D.raw j-D.gradient j) (w i))‖ ≤ Cρ := by
  obtain ⟨d,hEstimate⟩ := PhysicalInverseSpatialReadout.exists_pressureDensityRemainder_bound_from_original_source
    basis b a₀ (by omega)
  refine ⟨d,?_⟩
  intro T a R P hT hR hP ha hTs n hbn X v F K c β f f' Fjac J Y base prev I τ m ρ γ
    hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ ℬ hLow src hSrc hSrc₀ S hBase κ hρ Hp rawBase D hRaw hInv w Cρ
  let γ' := relativeMassResidual (fun z => (c z)⁻¹) v
  have hEq (s : I) (x : Space) : γ' (s,x) = γ (s,x) :=
    relativeMassResidual_inv_sound_of_ne_zero
      (((inv_pos.mpr (pow_pos (zero_lt_two.trans_le hP) a₀)).trans_le (hRange s x).1).ne')
  have hγ' (s : I) : ContDiff ℝ ∞ (fun x => γ' (s,x)) := by
    rw [show (fun x => γ' (s,x)) = fun x => γ (s,x) from funext (hEq s)]
    exact hγ s
  have hΓ₀' (s : I) : (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ' (s,x) :=
    (hΓ₀ s).mono fun x hx => hx.trans (hEq s x).symm
  have hRaw' : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (D.raw []) t x =
      weightedPressureBase a R v J.velocity F γ' (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x)) := by
    filter_upwards [hRaw,ae_timeInterior T] with t ht hInside
    exact ht.mono fun x hx => by
      rw [hx]
      unfold weightedPressureBase
      rw [hEq ⟨t,Ioo_subset_Icc_self hInside⟩ x]
  have hBound := hEstimate hT hR hP ha hTs hbn J Y base prev hRange hc hv hγ' B Γ E
    hB hΓ hB₀ hΓ₀' hLow src hSrc hSrc₀ hBase D hRaw' hInv
  have hOut (i : Fin m → Fin 3) : ‖spaceFirstSlabMultiplier hInv
      (spatialWeakCommutator (piolaSlabMultiplierTo m Hp) (fun j => D.raw j-D.gradient j) (w i))‖ ≤ Cρ := by
    simpa only [w,List.map_ofFn,Function.comp_def] using hBound i
  exact ⟨(norm_nonneg _).trans (hOut (fun _ => 0)),hOut⟩

end ChaplyginBlowup.Acoustic
