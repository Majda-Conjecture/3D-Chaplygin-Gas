import ChaplyginBlowup.AcousticScalarResidual
import ChaplyginBlowup.AcousticFiniteProducts

/-! Differentiate the actual velocity forcing and mass source under
finite-order time continuity of the physical coefficient multipliers. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

local notation "AcousticFibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 3600000 in
/-- Construct the original weighted forcing and its finite derivatives
using only a finite family of coefficient bounds. -/
theorem exists_weightedAcousticExogenous_finite_jets {T a R : ℝ} (hT : 0 < T) (n : ℕ)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hC : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U [] t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo n J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    let I := Icc (0:ℝ) T
    let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    (∀ t, ContDiff ℝ ∞ (K t)) → HasContinuousBoundedSpatialDerivativesTo n K →
    ∃ X : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo n X ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        X [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x)) := by
  intro I K hK hJets
  let τ := timeMeasure T
  let V (l : List Space) := acousticVectorInsert.compLpL 2 τ (U l)
  have hInsert (e : Space) {x y : SpatialL2} (h : IsSpatialWeakDerivative e x y) :
      IsSpatialWeakDerivative e (acousticVectorInsert x) (acousticVectorInsert y) :=
    IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) h
      (energyPairMap.comp (inr ℝ ℝ Space))
  have hV : HasTimeL2SpatialWeakDerivativesTo n V := hU.map acousticVectorInsert hInsert
  have hProduct := exists_timeL2_spatialJets_of_finiteMultiplier (E := AcousticFibre)
    hT.le n K hK hJets V hV
  rcases hProduct with ⟨D,hD,hDRep⟩
  refine ⟨J+D,hJ.add hD,?_⟩
  · have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    have hv : ∀ᵐ t ∂τ, V [] t = acousticVectorInsert (U [] t) :=
      acousticVectorInsert.coeFn_compLpL (U [])
    filter_upwards [Lp.coeFn_add (J []) (D []),hJ₀,hU₀,hDRep,hv,hTime]
      with t hSum hJt hUt hDt hVt ht
    let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    have hDrep : ∀ᵐ x ∂(volume : Measure Space),
        D [] t x = K s x (energyPairMap (0,u (t,x))) := by
      change ∀ᵐ x ∂(volume : Measure Space), D [] t x =
        K (projIcc 0 T hT.le t) x (V [] t x) at hDt
      rw [hs,hVt] at hDt
      filter_upwards [hDt,acousticVectorInsert_ae (U [] t),hUt] with x hx hIns hUtx
      rw [hx,hIns,hUtx]
    change ∀ᵐ x ∂(volume : Measure Space), (J []+D []) t x = _
    change (J []+D []) t = J [] t+D [] t at hSum
    rw [hSum]
    filter_upwards [Lp.coeFn_add (J [] t) (D [] t),hJt,hDrep] with x hsum hJx hDx
    change (J [] t+D [] t) x = J [] t x+D [] t x at hsum
    rw [hsum,hJx,hDx]
    change energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x)) +
      weightedVelocityAcousticSource a R c γ v (t,x) (energyPairMap (0,u (t,x))) = _
    exact weightedVelocityAcousticSource_add_input (a := a) (R := R) (c := c) (γ := γ) (f := f)
      (v := v) (u := u) (F := F) (z := (t,x)) (hC t (Ioc_subset_Icc_self ht) x)

end ChaplyginBlowup.Acoustic
