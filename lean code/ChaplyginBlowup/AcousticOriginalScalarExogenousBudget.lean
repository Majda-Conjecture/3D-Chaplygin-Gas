import ChaplyginBlowup.AcousticFiniteScalarProductBudget
import ChaplyginBlowup.AcousticScalarSoundPowerTrace
import ChaplyginBlowup.AcousticVelocityLogWeightJets
import ChaplyginBlowup.AcousticMassRawLeibniz
import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.AcousticScalarExogenousMassReadout

/-! Bound the actual scalar exogenous term of (3.65), including the
weighted external force and the negative recovered-velocity weight term. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 19000000 in
/-- Bound the finite derivatives of the original `weightedScalarBase`.
The given family is identified by its zeroth representative and weak
derivative uniqueness. High coefficient norms multiply only the original
fixed-low force and the fixed-low trace of the same velocity. -/
theorem exists_originalScalarExogenous_wordBound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 0 < R → 2 ≤ P →
    ∀ {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ {c f : SpaceTime → ℝ} {v u : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    ∀ (B : List Space → Trace T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun l => B l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    ∀ (J : List Space → TimeL2 T EnergySpace) (U : List Space → Trace T SpatialL2),
    HasTimeL2SpatialWeakDerivativesTo m J →
    (∀ s, HasSpatialWeakDerivativesTo m (fun l => U l s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (J [] t x).fst = conjugatingWeight a R x*f (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    ∀ (D : List Space → TimeL2 T EnergySpace) (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ))
      (M : List Space → Trace T (HilbertSpatialL2 ℝ →L[ℝ] HilbertSpatialL2 ℝ)),
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ (s : I) y, (M [] s y : Space → ℝ) =ᵐ[volume] fun x => ((c (s,x))^2)⁻¹*y x) →
    (∀ᵐ t ∂τ, X [] t = orderedJetProduct (fun j => M j (projIcc 0 T hT.le t))
      (fun j => (acousticScalarL2.compLpL 2 τ (D j)) t) []) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (D [] t x).fst = c (t,x)^2*weightedScalarBase a R c f u (t,x)) →
    let A (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
    let K (k : ℕ) := ‖acousticScalarL2‖*((2:ℝ)^k*(3:ℝ)^(k+1))*
      (‖staticScalarFeedbackMap‖*(|a| * R⁻¹*(max 1 (R⁻¹))^k*(2:ℝ)^((k+1)^2)))*
      ‖acousticVectorInsert‖
    let S (k : ℕ) := ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm J k+
      K k*(Real.sqrt T*‖spatialSobolevTraceSize U k‖)
    ∀ w : List (Fin 3), w.length ≤ m →
      ‖X (w.map axis)‖ ≤ S m+(2:ℝ)^w.length*C*
        (A m*((3:ℝ)^(b+1)*S b)+A b*((3:ℝ)^(m+1)*S m)) := by
  obtain ⟨C,hC,hProd⟩ := exists_finiteScalarProduct_timeJets_bound
  refine ⟨C,hC,?_⟩
  intro T a R P hT hR hP b m hb hbm c f v u I τ hRange hc hv B hB hB₀ J U hJ hU hJ₀ hU₀
    D X M hX hM hProd₀ hD₀ A K S w hw
  have hC₀ (s : I) (x : Space) : c (s,x) ≠ 0 :=
    ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange s x).1).ne'
  have hX₀ := scalarExogenous_base_of_massSourceProduct (a := a) (R := R) (f := f) (u := u)
    hT.le hC₀ D X M hM hProd₀ hD₀
  let k₀ := acousticScalarL2.compLpL 2 τ
  let F (l : List Space) := k₀ (J l)
  have hF : HasTimeL2SpatialWeakDerivativesTo m F :=
    hJ.map acousticScalarL2 (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space))
  have hF₀ : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F [] t x = conjugatingWeight a R x*f (t,x) := by
    filter_upwards [acousticScalarL2.coeFn_compLpL (J []),hJ₀] with t ht hsrc
    change F [] t = acousticScalarL2 (J [] t) at ht
    rw [ht]
    exact (acousticScalarL2_ae (J [] t)).trans hsrc
  obtain ⟨L,hL,hL₀,hLBound⟩ := exists_original_logWeightVelocity_scalarJets (a := a) hT.le hR U hU hU₀
  let p := projIcc 0 T hT.le
  let Q (q : ℕ) (s : I) (x : Space) := (c (s,x))⁻¹^q
  have hPower := acoustic_inverseSoundPower_words_of_finite_background hP B hB hB₀ hc hv hRange
  have hField (q : ℕ) (hq : q ≤ 2) (Y : List Space → TimeL2 T (HilbertSpatialL2 ℝ))
      (hY : HasTimeL2SpatialWeakDerivativesTo m Y) :
      ∃ Z : List Space → TimeL2 T (HilbertSpatialL2 ℝ),
        HasTimeL2SpatialWeakDerivativesTo m Z ∧
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = Q q (p t) x * Y [] t x) ∧
        ‖Z (w.map axis)‖ ≤ ‖Y (w.map axis)‖+(2:ℝ)^w.length*C*
          (A m*‖timeSpatialWordControl Y b‖+A b*‖timeSpatialWordControl Y m‖) := by
    have hQ := hPower q hq
    have hLow := hQ.2.2 b (by omega) hbm
    have hHigh := hQ.2.2 m (by omega) le_rfl
    obtain ⟨Z,hZ,hZ₀,hBound⟩ := hProd hT.le hb hbm (Q q) hQ.1 hQ.2.1 Y hY
      hLow.1 hHigh.1.le (fun s => ⟨fun j hj => (hLow.2 s j hj).2,hHigh.2 s⟩)
    exact ⟨Z,hZ,hZ₀,hBound w hw⟩
  obtain ⟨G,hG,hG₀,hGbd⟩ := hField 2 (by decide) F hF
  obtain ⟨V,hV,hV₀,hVbd⟩ := hField 1 (by decide) L hL
  have hBase : X [] = (G+V) [] := by
    apply Lp.ext
    have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hX₀,hF₀,hL₀,hG₀,hV₀,Lp.coeFn_add (G []) (V []),hTime]
      with t hx hf hl hg hv hAdd ht
    have hp : (p t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioc_subset_Icc_self ht))
    change (G []+V []) t = G [] t+V [] t at hAdd
    change X [] t = (G []+V []) t
    rw [hAdd]
    apply Lp.ext
    filter_upwards [hx,hf,hl,hg,hv,Lp.coeFn_add (G [] t) (V [] t)]
      with x hx' hf' hl' hg' hv' hSum
    change (G [] t+V [] t) x = G [] t x+V [] t x at hSum
    change G [] t x = (c (p t,x))⁻¹^2*F [] t x at hg'
    change V [] t x = (c (p t,x))⁻¹^1*L [] t x at hv'
    rw [hx',hSum,hg',hv',hp,hf',hl',pow_one]
    unfold weightedScalarBase
    ring
  have hFx (k : ℕ) (j : List (Fin 3)) (hj : j.length ≤ k) :
      ‖F (j.map axis)‖ ≤ ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm J k := by
    have hJ' := norm_coordinateWord_le_weightedInverseSourceSobolevNorm J hj j.get
    rw [List.ofFn_get] at hJ'
    exact (k₀.le_of_opNorm_le acousticScalarL2.norm_compLpL_le _).trans
      (mul_le_mul_of_nonneg_left hJ' (norm_nonneg _))
  have hFsum (k : ℕ) :
      ‖timeSpatialWordControl F k‖ ≤ (3:ℝ)^(k+1)*
        (‖acousticScalarL2‖*weightedInverseSourceSobolevNorm J k) := by
    apply norm_timeSpatialWordControl_le_of_wordNorm F k
      (mul_nonneg (norm_nonneg _) (weightedInverseSourceSobolevNorm_nonneg _ _))
    intro j hj d
    exact hFx k (List.ofFn d) (by simpa only [List.length_ofFn] using hj)
  have hLsum (k : ℕ) (hk : k ≤ m) :
      ‖timeSpatialWordControl L k‖ ≤ (3:ℝ)^(k+1)*(K k*(Real.sqrt T*‖spatialSobolevTraceSize U k‖)) := by
    apply norm_timeSpatialWordControl_le_of_wordNorm L k (by dsimp only [K]; positivity)
    intro j hj d
    exact hLBound k hk (List.ofFn d) (by simpa only [List.length_ofFn] using hj)
  have hTotal (k : ℕ) (hk : k ≤ m) :
      ‖timeSpatialWordControl F k‖+‖timeSpatialWordControl L k‖ ≤ (3:ℝ)^(k+1)*S k := by
    dsimp only [S]
    rw [mul_add]
    exact add_le_add (hFsum k) (hLsum k hk)
  have hLength : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw
  rw [hX.eq_of_base (hG.add hV) hBase _ hLength hLength]
  change ‖G (w.map axis)+V (w.map axis)‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add hGbd hVbd).trans ?_)
  calc
    _ = (‖F (w.map axis)‖+‖L (w.map axis)‖)+(2:ℝ)^w.length*C*
        (A m*(‖timeSpatialWordControl F b‖+‖timeSpatialWordControl L b‖)+
          A b*(‖timeSpatialWordControl F m‖+‖timeSpatialWordControl L m‖)) := by ring
    _ ≤ _ := by
      apply add_le_add (add_le_add (hFx m w hw) (hLBound m le_rfl w hw))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left (hTotal b hbm) (by dsimp only [A]; positivity))
        (mul_le_mul_of_nonneg_left (hTotal m le_rfl) (by dsimp only [A]; positivity))

end ChaplyginBlowup.Acoustic
