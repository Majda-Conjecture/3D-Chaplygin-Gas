import ChaplyginBlowup.AcousticFiniteSlabPressureTimeGraph
import ChaplyginBlowup.AcousticFiniteOriginalNeumannTrace
import ChaplyginBlowup.AcousticPressureSpatialJets

/-! Identify the finite pressure as the original mass projection of
the same acoustic and recovered velocity fields. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 19000000 in
/-- The vector part of the finite raw forcing and feedback represents the
same external and acoustic fields in the selected original drive. -/
theorem FiniteAcousticSlabSolution.rawPressure_rep_original
    {T a R : ℝ} (hT : 0 < T) {m : ℕ}
    {c γ f' : SpaceTime → ℝ} {v u F J₀ : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (U : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (Y : AcousticDriveSolution T hT c v f' J₀)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hSame : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(U.spatialTrace [] t x).fst,(U.spatialTrace [] t x).snd))
    (hE : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (E [] t x).snd = weightedPressureBase a R v u F γ (t,x))
    (A : TimeL2 T EnergySpace)
    (hA : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      A t x = rawSymmetricAcousticFeedback a R c v (0+t,x)
        (traceToLp hT.le (U.spatialTrace []) t x)) :
    let H := acousticVectorL2.compLpL 2 (timeMeasure T) (U.rawExternal []+A)
    ∀ᵐ t ∂timeMeasure T, (fun x => weightedPressureBase a R v u F γ (t,x)+
      weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) =ᵐ[volume] H t := by
  intro H
  let τ := timeMeasure T
  let W : Trace T EnergySpace := U.spatialTrace []
  let B := U.rawExternal []
  have hB : B = E [] := by
    apply Lp.ext
    simpa only [B,zero_add] using U.rawExternal_restriction []
  have hInside : ∀ᵐ t ∂τ, t ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  filter_upwards [acousticVectorL2.coeFn_compLpL (B+A),Lp.coeFn_add B A,
    hE,hA,Y.symmetricTrace_ae W hc hSame,hInside] with t ht hSum he ha hw hi
  change H t = acousticVectorL2 ((B+A) t) at ht
  change (B+A) t = B t+A t at hSum
  rw [ht,hSum]
  filter_upwards [acousticVectorL2_ae (B t+A t),Lp.coeFn_add (B t) (A t),he,ha,hw]
    with x hx hAdd he' ha' hw'
  change (B t+A t) x = B t x+A t x at hAdd
  change A t x = rawSymmetricAcousticFeedback a R c v (0+t,x) (traceToLp hT.le W t x) at ha'
  rw [hx,hAdd,hB,ha',zero_add,hw',
    rawSymmetricAcousticFeedback_eq_weighted a R c v (t,x) (hc ⟨t,hi⟩ x),
    weightedSymmetricAcousticFeedback_apply]
  change weightedPressureBase a R v u F γ (t,x)+
    weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x)) =
      (E [] t x).snd+weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))
  rw [he']

set_option maxHeartbeats 14000000 in
theorem FiniteAcousticSlabSolution.projectedPressure_rep_original
    {T a R κ : ℝ} (hT : 0 < T) {m : ℕ} (hκ : 0 < κ)
    {c γ f' : SpaceTime → ℝ} {v u F J₀ : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (U : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (Y : AcousticDriveSolution T hT c v f' J₀)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hSame : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(U.spatialTrace [] t x).fst,(U.spatialTrace [] t x).snd))
    (hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ (c (t,x))⁻¹)
    (hE : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (E [] t x).snd = weightedPressureBase a R v u F γ (t,x))
    (hPressure : IsMassSource (timeMeasure T) (fun t x => (c (t,x))⁻¹)
      (fun z => weightedPressureBase a R v u F γ z+
        weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source) :
    let P := acousticVectorL2.compLpL 2 (timeMeasure T) ((U.external+U.feedback) [])
    ∀ᵐ t ∂timeMeasure T, (P t : Space → Space) =ᵐ[volume] fun x => Y.source.q (t,x) := by
  intro P
  let τ := timeMeasure T
  obtain ⟨A,hA,_,hP,_⟩ := U.exists_projectedPressure
  let H := acousticVectorL2.compLpL 2 τ (U.rawExternal []+A [])
  have hRaw := U.rawPressure_rep_original hT Y hc hSame hE (A []) hA
  have hZ : MemLp Y.source.q 2 (τ.prod (volume : Measure Space)) :=
    (WithLp.sndL 2 ℝ ℝ Space).lipschitz.comp_memLp (WithLp.sndL 2 ℝ ℝ Space).map_zero Y.source_l2
  let Z := productL2Slices (E := Space) (μ := τ) (ν := (volume : Measure Space)) (hZ.toLp Y.source.q)
  have hZrep : ∀ᵐ t ∂τ, (fun x => Y.source.q (t,x)) =ᵐ[volume] Z t := by
    filter_upwards [productL2Slices_ae (hZ.toLp Y.source.q),Measure.ae_ae_eq_curry_of_prod hZ.coeFn_toLp]
      with t ht hy
    filter_upwards [ht,hy] with x hx hy'
    change Z t x = hZ.toLp Y.source.q (t,x) at hx
    change hZ.toLp Y.source.q (t,x) = Y.source.q (t,x) at hy'
    exact (hx.trans hy').symm
  have hMass := massSource_slabProjected_slices hPressure hρ H Z hRaw hZrep
  have hQ := U.massEquation_of_physicalDensity hT hρ
  have he : P = Z := hP.trans (hQ.eq_of_sliceEquation hκ hPos hMass)
  exact he.symm ▸ hZrep.mono (fun _ h => h.symm)

end ChaplyginBlowup.Acoustic
