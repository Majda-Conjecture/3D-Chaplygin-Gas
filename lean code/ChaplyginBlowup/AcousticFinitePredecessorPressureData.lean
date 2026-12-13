import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.AcousticFiniteDensityCoefficients
import ChaplyginBlowup.AcousticFiniteKineticTrace
import ChaplyginBlowup.AcousticFiniteExogenousJets
import ChaplyginBlowup.AcousticPressureMultiplierContinuity
import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.AcousticPressureSameKineticTrace

/-! Construct the pressure appearing in the Bessel remainder from the weak
mass equation at the preceding order. All multipliers are taken on the
closed time interval. Only the preceding velocity is used to form the raw
source, and both fields in its feedback come from the given acoustic state. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxRecDepth 5000 in
set_option maxHeartbeats 11000000 in
/-- Construct the original pressure from preceding fields under the finite
background orders allowed by the pressure step. -/
theorem AcousticDriveSolution.exists_finitePressureData_of_preceding_spatial_fields
    {T a R P : ℝ} {hT : 0 < T} (hR : 0 < R) (hP : 0 < P) (n : ℕ)
    {c f f' γ : SpaceTime → ℝ} {v J u F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace) (src : List Space → TimeL2 T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = u (t,x)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let H (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => (c (t,x))⁻¹) H Y.source →
    let ρ (t : ℝ) (x : Space) := (c (projIcc 0 T hT.le t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∃ (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T)) (base : spaceFirstL2 T)
      (Yp : AcousticFinitePressureSpatialData T n P⁻¹ ρ hρ hD Y.source base),
      (ρ =ᵐ[τ] fun t x => (c (t,x))⁻¹) ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x) := by
  intro I τ hcCont hcS hv hγ hRange Bg Γ hBg hΓ hBg₀ hΓ₀ U W src hU hW hu hW₀ hSrc hSrc₀ H hMass ρ D
  have hc₀ (t : ℝ) (ht : t ∈ I) (x : Space) : c (t,x) ≠ 0 :=
    ((inv_pos.mpr hP).trans_le (hRange ⟨t,ht⟩ x).1).ne'
  obtain ⟨hAgree,_,hρ,_,hLo,hDtop,hDm,hLip⟩ :=
    soundDensity_finite_spatial_coefficients_on_closedSlab n hT.le (inv_pos.mpr hP) hP
      hcCont hcS (fun t x => (hRange t x).1) (fun t x => (hRange t x).2) hv Bg hBg hBg₀
  let hD (l : List Space) (hl : l.length ≤ n) : MemLp (D l) ∞ (labelSlabMeasure T) :=
    hDtop l (by omega)
  have hρeq : ρ =ᵐ[τ] fun t x => (c (t,x))⁻¹ :=
    (ae_timeInterior T).mono fun t ht => funext (hAgree t (Ioo_subset_Icc_self ht))
  have hPhys : IsMassSource τ ρ H Y.source := by
    filter_upwards [hρeq,hMass] with t hρt ht
    rwa [hρt]
  obtain ⟨Z,hZ₀,hZ⟩ := Y.exists_kineticTraceJets_of_finite_spatial_background n (inv_pos.mpr hP) hcS
    (fun t x => (hRange t x).1) Bg
    (fun t l e hl => hBg t l e (by omega)) hBg₀ hv W hW hW₀
  let Ut (l : List Space) := traceToLp hT.le (U l)
  let Zt (l : List Space) := traceToLp hT.le (Z l)
  let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
  let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
  have hReg := pressureFeedback_continuousBoundedSpatialDerivatives_of_background
    (a := a) hR n hv hcS hγ Bg Γ hBg hΓ hBg₀ hΓ₀
  have hK : ∀ t, ContDiff ℝ ∞ (K t) := hReg.1.1
  have hQ : ∀ t, ContDiff ℝ ∞ (Q t) := hReg.2.1
  have hUt := (predecessor_traceToLp_spatialWord_bound hT.le U hU).1
  have hZt := (predecessor_traceToLp_spatialWord_bound hT.le Z hZ).1
  obtain ⟨M,hM,hMr⟩ := exists_weightedAcousticExogenous_finite_jets (a := a) (R := R)
    (γ := γ) hT n hc₀ Ut hUt hu src hSrc hSrc₀ hK hReg.1.2
  obtain ⟨B,hB,hBr⟩ := exists_timeL2_spatialJets_of_finiteMultiplier hT.le n Q hQ hReg.2.2 Zt hZt
  let raw (l : List Space) := acousticVectorL2.compLpL 2 τ ((M+B) l)
  have hRaw : HasTimeL2SpatialWeakDerivativesTo n raw :=
    (hM.add hB).map acousticVectorL2 (fun _ _ _ h => h.compLpL (WithLp.sndL 2 ℝ ℝ Space))
  have hZrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Zt [] t x =
      energyPairMap (Y.state.p (t,x),Y.state.q (t,x)) := by
    simpa only [Zt,hZ₀] using Y.kineticTrace_ae
  have hRep : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, raw [] t x = H (t,x) := by
    filter_upwards [ae_timeInterior T,hMr,hBr,hZrep,acousticVectorL2.coeFn_compLpL ((M+B) []),
      Lp.coeFn_add (M []) (B [])] with t ht he hb hz htRaw hsum
    let t₀ : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have htime : projIcc 0 T hT.le t = t₀ := projIcc_of_mem hT.le t₀.property
    change raw [] t = acousticVectorL2 ((M []+B []) t) at htRaw
    change (M []+B []) t = M [] t+B [] t at hsum
    rw [htRaw,hsum,map_add]
    filter_upwards [Lp.coeFn_add (acousticVectorL2 (M [] t)) (acousticVectorL2 (B [] t)),
      acousticVectorL2_ae (M [] t),acousticVectorL2_ae (B [] t),he,hb,hz]
      with x hadd hm hb' hex hprod hstate
    change (acousticVectorL2 (M [] t)+acousticVectorL2 (B [] t)) x =
      acousticVectorL2 (M [] t) x+acousticVectorL2 (B [] t) x at hadd
    (rw [hadd,hm,hb',hex,hprod,htime,hstate]; rfl)
  let rawS (l : List Space) := slabSpatialSlices T (raw l)
  have hS : HasSpatialWeakDerivativesTo n rawS := fun l e hl =>
    isSpatialWeakDerivative_slabSpatialSlices (hRaw l e hl)
  have hBase : ∀ᵐ t ∂τ, (fun x => H (t,x)) =ᵐ[volume] (slabSpatialSlices T).symm (rawS []) t := by
    filter_upwards [hRep] with t ht
    simp only [rawS,LinearIsometryEquiv.symm_apply_apply]
    filter_upwards [ht] with x hx
    exact hx.symm
  let proj := WithLp.sndL 2 ℝ ℝ Space
  have hSq : MemLp Y.source.q 2 (labelSlabMeasure T) :=
    proj.lipschitz.comp_memLp proj.map_zero Y.source_l2
  obtain ⟨Yp,hYraw⟩ := exists_finitePressureSpatialData_of_massEquation n (inv_pos.mpr hP) hρ
    (ae_of_all _ fun t => ae_of_all _ (hLo t)) hPhys Y.source_sobolev hSq rawS hS hBase hD
      (fun l _ => hDm l) (fun l hl => hLip l hl.le)
  refine ⟨hρ,hD,rawS [],Yp,hρeq,?_⟩
  simpa only [hYraw,rawS,LinearIsometryEquiv.symm_apply_apply] using hRep

/-- Preserve the spacetime-smooth interface; the pressure construction
uses only continuous density and smooth spatial slices. -/
theorem AcousticDriveSolution.exists_finitePressureData_of_preceding_fields
    {T a R P : ℝ} {hT : 0 < T} (hR : 0 < R) (hP : 0 < P) (n : ℕ)
    {c f f' γ : SpaceTime → ℝ} {v J u F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContDiffOn ℝ ∞ c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace) (src : List Space → TimeL2 T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = u (t,x)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let H (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => (c (t,x))⁻¹) H Y.source →
    let ρ (t : ℝ) (x : Space) := (c (projIcc 0 T hT.le t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∃ (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T)) (base : spaceFirstL2 T)
      (Yp : AcousticFinitePressureSpatialData T n P⁻¹ ρ hρ hD Y.source base),
      (ρ =ᵐ[τ] fun t x => (c (t,x))⁻¹) ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x) := by
  intro I τ hc
  exact Y.exists_finitePressureData_of_preceding_spatial_fields
    (a := a) (f := f) (γ := γ) (u := u) (F := F) hR hP n hc.continuousOn
    (fun t => contDiffOn_univ.mp
      (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩)))

/-- Preserve the published spatial-slice entry used by the original-source velocity chain.
Its type and proof are exactly the existing finite spatial-background construction. -/
alias AcousticDriveSolution.exists_finitePressureData_of_preceding_fields_slices :=
  AcousticDriveSolution.exists_finitePressureData_of_preceding_spatial_fields

end ChaplyginBlowup.Acoustic
