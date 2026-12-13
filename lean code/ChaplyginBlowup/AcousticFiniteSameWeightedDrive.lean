import ChaplyginBlowup.AcousticFiniteSlabEnergyIdentity
import ChaplyginBlowup.SymmetricSlabSamePhysicalCoefficients

/-! Identify finite spatial regularity on the selected original weighted
drive, by retaining its physical scalar and pressure sources. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational

/-- On the original interval the mass projection is exactly the one for
the physical density, including when its construction clamps time outside. -/
theorem FiniteAcousticSlabSolution.massEquation_of_physicalDensity
    {T a R : ℝ} (hT : 0 < T) {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (U : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space)) :
    IsTimeMassGradientProjection (fun t x => (c (t,x))⁻¹) hρ U.projection := by
  intro f
  have hMass := U.massEquation f
  filter_upwards [hMass,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
    with t ht hI
  have hρEq : acousticSlabDensity c 0 T hT.le t = fun x => (c (t,x))⁻¹ := by
    funext x
    simp only [acousticSlabDensity, projIcc_of_mem hT.le (Ioc_subset_Icc_self hI), zero_add]
  have hOp (z : SpatialL2) :
      spatialCoefficientL2 (densityOperator_memLp (U.densityMemLp t)) z =
        spatialCoefficientL2 (densityOperator_memLp (hρ t)) z := by
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae (densityOperator_memLp (U.densityMemLp t)) z,
      spatialCoefficientL2_ae (densityOperator_memLp (hρ t)) z] with x h₁ h₂
    exact h₁.trans ((congrArg (fun d => densityOperator d x (z x)) hρEq).trans h₂.symm)
  exact ⟨ht.1,(congrArg ((gradientSpace (volume : Measure Space)).starProjection : SpatialL2 → SpatialL2)
    (hOp _).symm).trans (ht.2.trans (congrArg
      ((gradientSpace (volume : Measure Space)).starProjection : SpatialL2 → SpatialL2) (hOp _)))⟩

set_option maxHeartbeats 18000000 in
/-- The finite solution and the selected original drive have the same
physical symmetric trace. The weak equation of the original drive may
be presented with different valid bounds on the same principal and lower
coefficients. -/
theorem FiniteAcousticSlabSolution.eq_trace_of_original_weightedDrive
    {T a R κ : ℝ} (hT : 0 < T) {m : ℕ} (hκ : 0 < κ)
    {c f f' : SpaceTime → ℝ} {v u F J : SpaceTime → Space}
    {S S' : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (U : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (Y : AcousticDriveSolution T hT c v f' J)
    (W : Trace T EnergySpace) (G : TimeL2 T EnergySpace)
    (hWeak : S'.IsWeakEvolution ⊤ 0 G (traceToLp hT.le W))
    (hPr : ∀ t ∈ Icc 0 T, ∀ i, S'.principal t i = S.principal t i)
    (hLo : ∀ t ∈ Icc 0 T, S'.lower t = S.lower t)
    (hc : ∀ t : Icc (0:ℝ) T, ∀ x, c (t,x) ≠ 0)
    (hW : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W t x).fst,(W t x).snd))
    (hG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      G t x = energyPairMap (c (t,x)^2*Y.source.p (t,x),Y.source.q (t,x)))
    (hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ (c (t,x))⁻¹)
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hPath : ContinuousOn (fun t => densityCoefficient (fun y => (c (t,y))⁻¹)
      (hρ t).1.aemeasurable (hSmall t)) (Icc 0 T))
    (hK : ∀ t, MemLp (fun x => weightedSymmetricAcousticFeedback a R c v (t,x)) ∞ (volume : Measure Space))
    (hKc : ContinuousOn (fun t => spatialCoefficientL2 (hK t)) (Icc 0 T)) :
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let b (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    let d (z : SpaceTime) := weightedScalarBase a R c f u z+
      weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)
    MemLp b 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) Y.state.p (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) d →
    IsMassSource (timeMeasure T) (fun t x => (c (t,x))⁻¹) (fun z =>
      weightedPressureBase a R v u F γ z+weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), E [] t x = energyPairMap
      (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) →
    U.spatialTrace [] = W := by
  intro γ b d hb hd hMass hPressure hE
  let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
  let p := Y.state.p
  let q := Y.state.q
  let P := weightedPressureBase a R v u F γ
  let D := weightedScalarBase a R c f u
  let F' (z : SpaceTime) := weightedSymmetricAcousticFeedback a R c v z (energyPairMap (c z^2*p z,q z))
  let K (t : ℝ) := spatialCoefficientL2 (hK t)
  let L (t : ℝ) := massProjectedAcousticForce (densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t))
  let hL : ContinuousOn L (Icc 0 T) := massProjectedAcousticForce_continuous.comp_continuousOn hPath
  let H (t : ℝ) := (L t).comp (K t)
  let hH : ContinuousOn H (Icc 0 T) := hL.clm_comp hKc
  have hPhysical := Y.weightedSymmetricSources_ae (a := a) (R := R) (f := f) (u := u) (F := F)
    hb hd hMass hPressure
  have hScalar : (fun z => c z^2*Y.source.p z) =ᵐ[(timeMeasure T).prod volume]
      fun z => c z^2*D z+(F' z).fst := by
    rw [← slabVolume_eq_prod]
    exact hPhysical.1
  have hTrace := Y.symmetricTrace_ae W hc hW
  have hFeedback : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      c (t,x)^2*Y.source.p (t,x) =
        c (t,x)^2*D (t,x)+(K t (traceToLp hT.le W t) x).fst ∧
      (F' (t,x)).snd = (K t (traceToLp hT.le W t) x).snd := by
    filter_upwards [Measure.ae_ae_of_ae_prod hScalar,hTrace] with t ht hw
    let w := traceToLp hT.le W t
    filter_upwards [ht,hw,spatialCoefficientL2_ae (hK t) w] with x hx hState hMult
    have he : K t w x = F' (t,x) := by
      change spatialCoefficientL2 (hK t) w x = _
      rw [hMult,hState]
    change _ = c (t,x)^2*D (t,x)+(K t w x).fst ∧ (F' (t,x)).snd = (K t w x).snd
    rw [he]
    exact ⟨hx,rfl⟩
  have hSource : G = boundedL2Multiplier (memLp_top_of_timeContinuousOn hL) (E [])+
      boundedL2Multiplier (memLp_top_of_timeContinuousOn hH) (traceToLp hT.le W) :=
    acoustic_symmetricForce_eq_projected hT hρ₀ (fun t => (hρ t).1.aemeasurable) hSmall hPath K hKc W G
      (E []) (g := fun z => c z^2*Y.source.p z) (g₀ := fun z => c z^2*D z)
      (J := P) (j := fun z => (F' z).snd) (S := Y.source) hG hE hPhysical.2 hFeedback
  have hWeak' : S.IsWeakEvolution ⊤ 0 G (traceToLp hT.le W) :=
    hWeak.of_same_coefficients hPr hLo
  have hQ : IsTimeMassGradientProjection ρ hρ U.projection := U.massEquation_of_physicalDensity hT hρ
  have hProj (A : TimeL2 T EnergySpace) :
      acousticProjectedSource U.projection A = boundedL2Multiplier (memLp_top_of_timeContinuousOn hL) A :=
    hQ.acousticProjectedSource_eq_multiplier hκ hPos hρ₀ hSmall hPath A
  apply U.eq_trace_of_weighted_weakEvolution hT (fun t ht x => hc ⟨t,ht⟩ x) hK hKc L hL hProj W
  rw [← hSource]
  exact hWeak'

end ChaplyginBlowup.Acoustic
