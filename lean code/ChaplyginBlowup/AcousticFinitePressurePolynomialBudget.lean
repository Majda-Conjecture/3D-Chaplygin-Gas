import ChaplyginBlowup.AcousticFinitePressurePredecessorSharp

/-! Preserve the manuscript's polynomial low-background budget when
normalizing the sound-speed range in the finite predecessor pressure bound. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 12000000 in
/-- The actual predecessor pressure estimate accepts the original
polynomial sound-speed bounds. The parameter and all exponents remain
independent of the current Sobolev order and high background norms. -/
theorem AcousticDriveSolution.exists_finitePressureGradient_bound_from_polynomial_spatial_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d dFixed : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f γ f' : SpaceTime → ℝ} {v u F K : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f' K),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (t : I) x, c (t,x) ∈ Icc (P^a₀)⁻¹ (P^a₀)) → ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
      (src : List Space → TimeL2 T EnergySpace) (rate displacement : List Space → spaceFirstL2 T),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = u (t,x)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let ρ (z : SpaceTime) := (c z)⁻¹
    let r := ∫ t, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space) ∂τ
    let S := weightedInverseSourceSobolevNorm src
    let V (j : ℕ) := weightedInversePhysicalSobolevNorm j r U W rate displacement
    V b ≤ P^a₀*S b →
    let H (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => ρ (t,x)) H Y.source →
    let ρ' (t : ℝ) (x : Space) := (c (projIcc 0 T hT.le t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ' z.1)) z.2
    let C := P^(d*(n+2))*Real.exp ((d:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)))
    ∃ (hρ : ∀ t, MemLp (ρ' t) ∞ (volume : Measure Space))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T)) (base : spaceFirstL2 T)
      (Yp : AcousticFinitePressureSpatialData T n (P^(a₀+1))⁻¹ ρ' hρ hD Y.source base),
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x)) ∧
      labelTimeSobolevNorm Yp.gradient b ≤ P^dFixed*S b ∧
      labelTimeSobolevNorm Yp.gradient n ≤ C*(S n+V n+B (n+1)*S b) := by
  obtain ⟨d,dFixed,hPressure⟩ := AcousticDriveSolution.exists_finitePressureGradient_bound_from_spatial_sources A b a₀ hb
  refine ⟨(a₀+1)*d,(a₀+1)*dFixed,?_⟩
  intro T a R P hT hR hP ha hTs n hbn c f γ f' v u F K Y I τ hRange hcCont hc hv hγ
    G Γ E hG hΓ hG₀ hΓ₀ B hLow U W src rate displacement hU hW hu hW₀ hSrc hSrc₀
    ρ r S V hBase H hMass ρ' D C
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
  have hBaseQ : V b ≤ Q^a₀*S b := hBase.trans
    (mul_le_mul_of_nonneg_right hPow (weightedInverseSourceSobolevNorm_nonneg src b))
  obtain ⟨hρ,hD,base,Yp,hRaw,hFixed,hHigh⟩ := hPressure (P := Q) hT hR hQ ha
    (hTs.trans hPow) hbn Y hRangeQ hcCont hc hv hγ G Γ E hG hΓ hG₀ hΓ₀ (hLow.trans hPow)
    U W src rate displacement hU hW hu hW₀ hSrc hSrc₀ hBaseQ hMass
  refine ⟨hρ,hD,base,Yp,hRaw,?_,?_⟩
  · exact hFixed.trans_eq (by dsimp only [Q]; rw [← pow_mul])
  let θ := ((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)
  have hθ : 0 ≤ θ := mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hd : d ≤ (a₀+1)*d := by
    simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ a₀+1 by omega)
  have hCoef : Q^(d*(n+2))*Real.exp ((d:ℝ)*θ) ≤
      P^(((a₀+1)*d)*(n+2))*Real.exp ((((a₀+1)*d:ℕ):ℝ)*θ) := by
    have hPower : Q^(d*(n+2)) = P^(((a₀+1)*d)*(n+2)) := by
      dsimp only [Q]
      rw [← pow_mul]
      congr 1
      ring
    rw [hPower]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hθ)) (pow_nonneg hPpos.le _)
  have hArgs : 0 ≤ S n+V n+B (n+1)*S b := by
    have hS₀ := weightedInverseSourceSobolevNorm_nonneg src n
    have hSb := weightedInverseSourceSobolevNorm_nonneg src b
    have hV₀ := weightedInversePhysicalSobolevNorm_nonneg hT.le n U W rate displacement (r := r)
    have hB : 0 ≤ B (n+1) := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
    exact add_nonneg (add_nonneg hS₀ hV₀) (mul_nonneg hB hSb)
  exact hHigh.trans (mul_le_mul_of_nonneg_right hCoef hArgs)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
/-- Preserve the jointly smooth entry without changing its input type. -/
theorem AcousticDriveSolution.exists_finitePressureGradient_bound_from_polynomial_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d dFixed : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f γ f' : SpaceTime → ℝ} {v u F K : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f' K),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (t : I) x, c (t,x) ∈ Icc (P^a₀)⁻¹ (P^a₀)) → ContDiffOn ℝ ∞ c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
      (src : List Space → TimeL2 T EnergySpace) (rate displacement : List Space → spaceFirstL2 T),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = u (t,x)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let ρ (z : SpaceTime) := (c z)⁻¹
    let r := ∫ t, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space) ∂τ
    let S := weightedInverseSourceSobolevNorm src
    let V (j : ℕ) := weightedInversePhysicalSobolevNorm j r U W rate displacement
    V b ≤ P^a₀*S b →
    let H (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => ρ (t,x)) H Y.source →
    let ρ' (t : ℝ) (x : Space) := (c (projIcc 0 T hT.le t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ' z.1)) z.2
    let C := P^(d*(n+2))*Real.exp ((d:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)))
    ∃ (hρ : ∀ t, MemLp (ρ' t) ∞ (volume : Measure Space))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T)) (base : spaceFirstL2 T)
      (Yp : AcousticFinitePressureSpatialData T n (P^(a₀+1))⁻¹ ρ' hρ hD Y.source base),
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x)) ∧
      labelTimeSobolevNorm Yp.gradient b ≤ P^dFixed*S b ∧
      labelTimeSobolevNorm Yp.gradient n ≤ C*(S n+V n+B (n+1)*S b) := by
  obtain ⟨d,dFixed,h⟩ := AcousticDriveSolution.exists_finitePressureGradient_bound_from_polynomial_spatial_background A b a₀ hb
  refine ⟨d,dFixed,?_⟩
  intro T a R P hT hR hP ha hTs n hbn c f γ f' v u F K Y I τ hRange hc
  exact h (f := f) (γ := γ) (u := u) (F := F) hT hR hP ha hTs hbn Y hRange
    hc.continuousOn (fun t => contDiffOn_univ.mp
      (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩)))

/-- Preserve the published spatial-slice entry used by the original-source velocity chain.
Its type and proof are exactly the existing finite spatial-background construction. -/
alias AcousticDriveSolution.exists_finitePressureGradient_bound_from_polynomial_background_slices :=
  AcousticDriveSolution.exists_finitePressureGradient_bound_from_polynomial_spatial_background

end ChaplyginBlowup.Acoustic
