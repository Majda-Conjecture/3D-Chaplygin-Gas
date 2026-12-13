import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticFiniteMixedTimeProduct
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.AcousticFiniteVelocitySourceFormula
import ChaplyginBlowup.AcousticFiniteVelocitySourceMixedCoefficient
import ChaplyginBlowup.WeightedPhysicalSobolevTrace

/-! The raw exogenous source of the physical symmetric acoustic equation.
The given recovered velocity is used in both source components. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1200000 in
/-- Form the original weighted scalar and vector source at order `m` from
the external force and the actual recovered velocity. The derivatives of
`γ` and `Dv` at the top order enter in spatial L². -/
theorem exists_weightedAcousticExogenous_mixedSpatialJets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hT : 0 ≤ T) (hR : 0 < R) {m : ℕ} (hm : 5 ≤ m)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hC : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT (U []) t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    ∃ E : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo m E ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x)) := by
  let I := Icc (0:ℝ) T
  let X (l : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U l)
  let V (l : List Space) := traceToLp hT (X l)
  have hX (t : I) : HasSpatialWeakDerivativesTo m (fun l => X l t) := by
    intro l e hl
    exact IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) (hU t l e hl)
      (energyPairMap.comp (inr ℝ ℝ Space))
  have hV : HasTimeL2SpatialWeakDerivativesTo m V := by
    intro l e hl
    filter_upwards [traceToLp_ae hT (X l),traceToLp_ae hT (X (e::l))] with t ht hs
    change V l t = X l (projIcc 0 T hT t) at ht
    change V (e::l) t = X (e::l) (projIcc 0 T hT t) at hs
    rw [ht,hs]
    exact hX (projIcc 0 T hT t) l e hl
  let K (t : I) (x : Space) := acousticWeightFeedback a R c v (t,x)
  obtain ⟨hK,hKJet⟩ := acousticWeightFeedback_continuousBoundedSpatialDerivatives (a := a)
    hR m hc hv G hG hG₀
  obtain ⟨W,hW,hW₀⟩ := exists_timeL2_spatialJets_of_finiteMultiplier hT m K hK hKJet V hV
  let A (t : I) (x : Space) := vectorDriftMap (γ (t,x)) +
    pressureSkewMap ((2:ℝ) • velocityJacobian v (t,x))
  obtain ⟨hA,hAJet,B,hB,hWords⟩ := exists_finiteVelocitySourceMixedCoefficient basis hm
    hc hv hγ G Γ hG hΓ hG₀ hΓ₀
  obtain ⟨L,hL,_⟩ := exists_finite_spatialMultiplierTrace A hA hAJet
  obtain ⟨_,_,hMixed⟩ := exists_timeL2_acousticMixedMatrixProduct basis
  have hCap (w : List (Fin 3)) (hw : w.length ≤ m) : ‖X (w.map axis)‖ ≤ spatialWordNormSum X m := by
    simpa only [List.ofFn_get] using norm_coordinateWord_le_spatialWordNormSum X hw w.get
  obtain ⟨D,hD,hD₀,_⟩ := hMixed hT hm A hA (L []) (hL [] le_rfl) hB hWords X hX
    (spatialWordNormSum_nonneg X m) hCap
  have hV₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      V [] t x = energyPairMap (0,u (t,x)) := by
    filter_upwards [traceToLp_ae hT (X []),traceToLp_ae hT (U []),hU₀] with t hXt hUt ht
    change V [] t = X [] (projIcc 0 T hT t) at hXt
    change traceToLp hT (U []) t = U [] (projIcc 0 T hT t) at hUt
    rw [hXt]
    change ∀ᵐ x ∂(volume : Measure Space), acousticVectorInsert (U [] (projIcc 0 T hT t)) x = _
    rw [← hUt]
    filter_upwards [acousticVectorInsert_ae (traceToLp hT (U []) t),ht] with x hx hu
    rw [hx,hu]
  refine ⟨J+(W+D),hJ.add (hW.add hD),?_⟩
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Lp.coeFn_add (J []) ((W+D) []),Lp.coeFn_add (W []) (D []),
    hJ₀,hW₀,hD₀,hV₀,hTime] with t hTotal hWD hj hw hd hu ht
  let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
  have hs : projIcc 0 T hT t = s := projIcc_of_mem hT s.property
  change (J []+(W []+D [])) t = J [] t+(W []+D []) t at hTotal
  change (W []+D []) t = W [] t+D [] t at hWD
  change ∀ᵐ x ∂(volume : Measure Space), (J []+(W []+D [])) t x = _
  rw [hTotal,hWD]
  filter_upwards [Lp.coeFn_add (J [] t) (W [] t+D [] t),Lp.coeFn_add (W [] t) (D [] t),
    hj,hw,hd,hu] with x hTotalx hWDx hjx hwx hdx hux
  change (J [] t+(W [] t+D [] t)) x = J [] t x+(W [] t+D [] t) x at hTotalx
  change (W [] t+D [] t) x = W [] t x+D [] t x at hWDx
  change D [] t x = A (projIcc 0 T hT t) x (V [] t x) at hdx
  rw [hTotalx,hWDx,hjx,hwx,hdx,hs,hux]
  have hSource : K s x (energyPairMap (0,u (t,x)))+A s x (energyPairMap (0,u (t,x))) =
      weightedVelocityAcousticSource a R c γ v (t,x) (energyPairMap (0,u (t,x))) := by
    let z := (t,x)
    let y := energyPairMap (0,u z)
    change acousticWeightFeedback a R c v z y +
      (vectorDriftMap (γ z) + pressureSkewMap ((2:ℝ) • velocityJacobian v z)) y =
      weightedVelocityAcousticSource a R c γ v z y
    rw [weightedVelocityAcousticSource_eq_weight_add_gamma_sub_jacobian]
    rw [_root_.add_apply,← add_assoc]
  rw [hSource]
  exact weightedVelocityAcousticSource_add_input (a := a) (R := R) (c := c) (γ := γ)
    (f := f) (v := v) (u := u) (F := F) (z := (t,x)) (hC s x)

end ChaplyginBlowup.Acoustic
