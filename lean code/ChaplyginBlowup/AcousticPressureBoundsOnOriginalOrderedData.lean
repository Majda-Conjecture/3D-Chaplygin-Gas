import ChaplyginBlowup.AcousticFinitePressurePredecessorSharp
import ChaplyginBlowup.WeightedInverseSameSolutionOutput

/-! Apply the predecessor pressure budgets to an already selected ordered
pressure object. All velocity, acoustic and kinematic traces belong to the
same original solution. The high background only multiplies its fixed-low
original external source. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 4000000 in
/-- The original ordered pressure data, such as those read from the finite
acoustic equation, inherit both fixed-low and predecessor raw/gradient
bounds. No pressure norm bound is an input. -/
theorem PhysicalInverseSpatialReadout.exists_pressureBounds_on_original_ordered_data
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d dFixed : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n N : ℕ}, b ≤ n → n ≤ N →
    ∀ {X v F K : SpaceTime → Space} {c β f f' : SpaceTime → ℝ}
      {Fjac : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β Fjac)
      (Y : AcousticDriveSolution T hT c v f' K)
      (base : PhysicalInverseSpatialReadout J Y b)
      (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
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
    HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let S := weightedInverseSourceSobolevNorm src
    base.sobolevSize b ≤ P^a₀*S b →
    let H (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    ∀ {κ : ℝ} {ρp : ℝ → Space → ℝ}
      {hρp : ∀ t, MemLp (ρp t) ∞ (volume : Measure Space)}
      {Hp : ∀ l : List Space, l.length ≤ N → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρp z.1)) z.2) ∞ (labelSlabMeasure T)},
    ρp =ᵐ[τ] (fun t x => (c (t,x))⁻¹) →
    ∀ {rawBase : spaceFirstL2 T}
      (Yp : AcousticFinitePressureSpatialData T N κ ρp hρp Hp Y.source rawBase),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x)) →
    let C := P^(d*(n+2))*Real.exp ((d:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)))
    (labelTimeSobolevNorm Yp.raw b ≤ P^dFixed*S b ∧
      labelTimeSobolevNorm Yp.gradient b ≤ P^dFixed*S b) ∧
    labelTimeSobolevNorm Yp.raw n ≤ C*(S n+prev.sobolevSize n+B (n+1)*S b) ∧
    labelTimeSobolevNorm Yp.gradient n ≤ C*(S n+prev.sobolevSize n+B (n+1)*S b) := by
  obtain ⟨d,dFixed,hPressure⟩ :=
    exists_finitePredecessorPressure_raw_and_gradient_cubicLog_of_spatial_background A b a₀ hb
  refine ⟨(a₀+1)*d,(a₀+1)*dFixed,?_⟩
  intro T a R P hT hR hP ha hTs n N hbn hnN X v F K c β f f' Fjac J Y base prev
    I τ ρ γ hRange hc hv hγ G Γ E hG hΓ hG₀ hΓ₀ B hLow src hSrc hSrc₀ S hBase H
    κ ρp hρp Hp hρeq rawBase Yp hRaw C
  let Q := P^(a₀+1)
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hPQ : P ≤ Q := by
    simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ a₀+1 by omega)
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hPA : P^a₀ ≤ Q := pow_le_pow_right₀ hP₁ (Nat.le_succ a₀)
  have hPow : P^a₀ ≤ Q^a₀ := pow_le_pow_left₀ hPpos.le hPQ _
  have hRangeQ (t : I) (x : Space) : c (t,x) ∈ Icc Q⁻¹ Q :=
    ⟨(inv_le_inv₀ (zero_lt_two.trans_le hQ) (pow_pos hPpos _)).mpr hPA |>.trans (hRange t x).1,
      (hRange t x).2.trans hPA⟩
  have hc₀ (t : I) (x : Space) : c (t,x) ≠ 0 :=
    ((inv_pos.mpr (pow_pos hPpos _)).trans_le (hRange t x).1).ne'
  have hPrevBase : prev.sobolevSize b ≤ Q^a₀*S b := by
    rw [prev.sobolevSize_eq base hbn le_rfl hc₀]
    exact hBase.trans (mul_le_mul_of_nonneg_right hPow (weightedInverseSourceSobolevNorm_nonneg src b))
  have hRawTrace : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x =
      weightedPressureBase a R v J.velocity F γ (t,x)+weightedPressureOperator a R c v (t,x)
        ((traceToLp hT.le Y.energyTrace t x).fst,(traceToLp hT.le Y.energyTrace t x).snd) := by
    filter_upwards [hRaw,Y.kineticTrace_ae] with t ht htY
    filter_upwards [ht,htY] with x hx hy
    rw [hy]
    exact hx
  let r := ∫ t, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space) ∂τ
  have h := hPressure (P := Q) (r := r) (hT := hT) (f := f) (u := J.velocity) (F := F)
    hR hQ ha (hTs.trans hPow) hbn hnN hRangeQ hv hc hγ Y prev.velocity prev.acoustic
    prev.velocity_spatial prev.acoustic_spatial prev.acoustic_rep prev.velocity_ae src hSrc hSrc₀
    hρeq Yp hRawTrace G Γ E hG hΓ hG₀ hΓ₀ (hLow.trans hPow) prev.rate prev.displacement hPrevBase
  have hFixed : Q^dFixed*S b = P^((a₀+1)*dFixed)*S b := by
    dsimp only [Q]
    rw [← pow_mul]
  let θ := ((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)
  have hθ : 0 ≤ θ := mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hd : d ≤ (a₀+1)*d := by
    simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ a₀+1 by omega)
  have hCoef : Q^(d*(n+2))*Real.exp ((d:ℝ)*θ) ≤ C := by
    have hPower : Q^(d*(n+2)) = P^(((a₀+1)*d)*(n+2)) := by
      dsimp only [Q]
      rw [← pow_mul]
      congr 1
      ring
    rw [hPower]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hθ)) (pow_nonneg hPpos.le _)
  have hArgs : 0 ≤ S n+prev.sobolevSize n+B (n+1)*S b := by
    exact add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg src n)
      (weightedInversePhysicalSobolevNorm_nonneg hT.le n prev.velocity prev.acoustic prev.rate prev.displacement))
      (mul_nonneg (by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity)
        (weightedInverseSourceSobolevNorm_nonneg src b))
  exact ⟨⟨h.1.1.trans_eq hFixed,h.1.2.trans_eq hFixed⟩,
    h.2.1.trans (mul_le_mul_of_nonneg_right hCoef hArgs),
    h.2.2.trans (mul_le_mul_of_nonneg_right hCoef hArgs)⟩

end ChaplyginBlowup.Acoustic
