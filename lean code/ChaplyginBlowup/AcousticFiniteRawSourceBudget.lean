import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.FiniteTimeL2MultiplierTraceProduct
import ChaplyginBlowup.TimeL2OrderedProductBudget
import ChaplyginBlowup.AcousticContinuousPressureResidual

/-! Numerical bounds for the raw source of the same finite pressure
object, using the two actual finite multiplier traces. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev

set_option maxHeartbeats 12000000 in
/-- The zeroth raw-source identity determines every finite derivative.
Only the two lower-order commutators enter its numerical bound. -/
theorem AcousticFinitePressureSpatialData.norm_raw_word_le_of_finite_feedback
    {T κ : ℝ} (hT : 0 ≤ T) {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T}
    (Y : AcousticFinitePressureSpatialData T n κ ρ hρ H S F)
    (U W J : List Space → TimeL2 T EnergySpace)
    (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hW : HasTimeL2SpatialWeakDerivativesTo n W)
    (hJ : HasTimeL2SpatialWeakDerivativesTo n J)
    (M N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (hM : ∀ l e, l.length < n → ∀ t : Icc (0:ℝ) T, ∀ {u v : EnergySpace},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M l t u) (M l t v+M (e::l) t u))
    (hN : ∀ l e, l.length < n → ∀ t : Icc (0:ℝ) T, ∀ {u v : EnergySpace},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (N l t u) (N l t v+N (e::l) t u))
    (hBase : ∀ᵐ t ∂timeMeasure T, let r := projIcc 0 T hT t
      (slabSpatialSlices T).symm (Y.raw []) t =
        acousticVectorL2 (J [] t+M [] r (U [] t)+N [] r (W [] t)))
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hCap₁ : ∀ t, ‖M [] t‖ ≤ D₁) (hCap₂ : ∀ t, ‖N [] t‖ ≤ D₂)
    (l : List Space) (hl : l.length ≤ n) (g₁ g₂ : TimeL2 T ℝ)
    (hComm₁ : ∀ᵐ t ∂timeMeasure T, let r := projIcc 0 T hT t
      ‖spatialWeakCommutator (fun j => M j r) (fun j => U j t) l‖ ≤ ‖g₁ t‖)
    (hComm₂ : ∀ᵐ t ∂timeMeasure T, let r := projIcc 0 T hT t
      ‖spatialWeakCommutator (fun j => N j r) (fun j => W j t) l‖ ≤ ‖g₂ t‖) :
    ‖Y.raw l‖ ≤ ‖acousticVectorL2‖*
      (‖J l‖+D₁*‖U l‖+‖g₁‖+D₂*‖W l‖+‖g₂‖) := by
  let τ := timeMeasure T
  let r := projIcc 0 T hT
  obtain ⟨V,hV,hVS⟩ := exists_timeL2_spatialJets_of_finiteMultiplierTrace hT n M hM U hU
  obtain ⟨X,hX,hXS⟩ := exists_timeL2_spatialJets_of_finiteMultiplierTrace hT n N hN W hW
  let Z := J+V+X
  let P := acousticVectorL2.compLpL 2 τ
  let K (j : List Space) := P (Z j)
  have hK : HasTimeL2SpatialWeakDerivativesTo n K :=
    ((hJ.add hV).add hX).map acousticVectorL2
      (fun _ _ _ h => h.compLpL (WithLp.sndL 2 ℝ ℝ Space))
  let R (j : List Space) := (slabSpatialSlices T).symm (Y.raw j)
  have hR : HasTimeL2SpatialWeakDerivativesTo n R := by
    intro j e hj
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [R,LinearIsometryEquiv.apply_symm_apply] using Y.raw_spatial j e hj
  have hZero : R [] = K [] := by
    apply Lp.ext
    filter_upwards [hBase,hVS [],hXS [],acousticVectorL2.coeFn_compLpL (Z []),
      Lp.coeFn_add (J []) (V []),Lp.coeFn_add (J []+V []) (X [])]
      with t ht hv hx hp ha hb
    change K [] t = acousticVectorL2 (Z [] t) at hp
    change (J []+V []) t = J [] t+V [] t at ha
    change Z [] t = (J []+V []) t+X [] t at hb
    change R [] t = acousticVectorL2 (J [] t+M [] (r t) (U [] t)+N [] (r t) (W [] t)) at ht
    rw [orderedJetProduct_nil] at hv hx
    rw [hp,hb,ha,hv,hx]
    exact ht
  have hEq : R l = K l := hR.eq_of_base hK hZero l hl hl
  have hFirst : ‖J l+V l‖ ≤ ‖J l‖+D₁*‖U l‖+‖g₁‖ := by
    apply norm_timeL2_add_orderedSpatialProduct_le_of_timeL2_commutator hD₁
      l U (J l) (J l+V l) g₁ (fun t j => M j (r t))
    filter_upwards [hVS l,hComm₁,Lp.coeFn_add (J l) (V l)] with t hv hc ha
    change (J l+V l) t = J l t+V l t at ha
    exact ⟨ha.trans (congrArg (J l t+·) hv),hCap₁ (r t),hc⟩
  have hSecond : ‖Z l‖ ≤ ‖J l+V l‖+D₂*‖W l‖+‖g₂‖ := by
    apply norm_timeL2_add_orderedSpatialProduct_le_of_timeL2_commutator hD₂
      l W (J l+V l) (Z l) g₂ (fun t j => N j (r t))
    filter_upwards [hXS l,hComm₂,Lp.coeFn_add (J l+V l) (X l)] with t hx hc ha
    change Z l t = (J l+V l) t+X l t at ha
    exact ⟨ha.trans (congrArg ((J l+V l) t+·) hx),hCap₂ (r t),hc⟩
  calc
    ‖Y.raw l‖ = ‖P (Z l)‖ :=
      ((slabSpatialSlices T).symm.norm_map _).symm.trans (congrArg norm hEq)
    _ ≤ ‖acousticVectorL2‖*‖Z l‖ := P.le_of_opNorm_le acousticVectorL2.norm_compLpL_le _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hSecond.trans (add_le_add (add_le_add hFirst le_rfl) le_rfl)) (norm_nonneg _)

set_option maxHeartbeats 12000000 in
/-- Identify the actual pressure source with the two finite feedback
multipliers acting on the same velocity and kinetic acoustic field. -/
theorem AcousticFinitePressureSpatialData.raw_base_eq_finite_feedback
    {T κ a R : ℝ} (hT : 0 < T) {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F₀ : spaceFirstL2 T}
    (Y : AcousticFinitePressureSpatialData T n κ ρ hρ H S F₀)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hc : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (U : List Space → TimeL2 T SpatialL2)
    (W J : List Space → TimeL2 T EnergySpace)
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, U [] t x = u (t,x))
    (hJ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x)))
    (hRaw : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Y.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) ((W [] t x).fst,(W [] t x).snd))
    (M N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
    (hM : ∀ (t : Icc (0:ℝ) T) z, (M [] t z : Space → AcousticFibre) =ᵐ[volume]
      fun x => weightedVelocityAcousticSource a R c γ v (t,x) (z x))
    (hN : ∀ (t : Icc (0:ℝ) T) z, (N [] t z : Space → AcousticFibre) =ᵐ[volume]
      fun x => weightedKineticPressureFeedback a R c v (t,x) (z x)) :
    let V (l : List Space) := acousticVectorInsert.compLpL 2 (timeMeasure T) (U l)
    ∀ᵐ t ∂timeMeasure T, let r := projIcc 0 T hT.le t
      (slabSpatialSlices T).symm (Y.raw []) t =
        acousticVectorL2 (J [] t+M [] r (V [] t)+N [] r (W [] t)) := by
  intro V
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hu,hJ,hRaw,hTime,acousticVectorInsert.coeFn_compLpL (U [])]
    with t hut hjt hrt ht hvt
  let r := projIcc 0 T hT.le t
  let t₀ : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
  have hr : r = t₀ := projIcc_of_mem hT.le t₀.property
  change V [] t = acousticVectorInsert (U [] t) at hvt
  rw [show V [] t = acousticVectorInsert (U [] t) from hvt]
  apply Lp.ext
  let A := M [] r (acousticVectorInsert (U [] t))
  let B := N [] r (W [] t)
  filter_upwards [hrt,hjt,hut,hM r (acousticVectorInsert (U [] t)),hN r (W [] t),
    acousticVectorInsert_ae (U [] t),acousticVectorL2_ae (J [] t+A+B),
    Lp.coeFn_add (J [] t) A,Lp.coeFn_add (J [] t+A) B]
    with x hraw hsrc hvel hma hnb hins hvec hadd₁ hadd₂
  change acousticVectorL2 (J [] t+A+B) x = ((J [] t+A+B : EnergySpace) x).snd at hvec
  change (J [] t+A) x = J [] t x+A x at hadd₁
  change (J [] t+A+B) x = (J [] t+A) x+B x at hadd₂
  change A x = weightedVelocityAcousticSource a R c γ v (r,x)
    (acousticVectorInsert (U [] t) x) at hma
  change B x = weightedKineticPressureFeedback a R c v (r,x) (W [] t x) at hnb
  rw [hvec,hadd₂,hadd₁,hsrc,hma,hnb,hins,hvel,hr]
  rw [weightedVelocityAcousticSource_add_input (a := a) (R := R)
    (c := c) (γ := γ) (f := f) (v := v) (u := u) (F := F) (z := (t,x))
      (hc t t₀.property x)]
  exact hraw

end ChaplyginBlowup.Acoustic
