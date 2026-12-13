import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.FiniteSpatialMultiplierTameNorm
import ChaplyginBlowup.AcousticFixedFluxCoefficientCap
import ChaplyginBlowup.SpatialWordTimeControl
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
/-- Bound the actual scalar forcing at a fixed step. The original weighted
force and the recovered velocity are split only by their actual coefficients,
with no use of the current acoustic trace. -/
theorem exists_originalScalarExogenous_fixed_wordBound (b a₀ : ℕ) :
    ∃ d : ℕ,
    ∀ {T a R P : ℝ} (hT : 0 < T), 0 < R → 2 ≤ P →
    ∀ {m : ℕ}, m ≤ b →
    ∀ {c γ f : SpaceTime → ℝ} {v u : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ s, HasSpatialWeakDerivativesTo (b+4) (fun l => B l s)) →
    (∀ s, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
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
    let K (k : ℕ) := ‖acousticScalarL2‖*((2:ℝ)^k*(3:ℝ)^(k+1))*
      (‖staticScalarFeedbackMap‖*(|a| * R⁻¹*(max 1 (R⁻¹))^k*(2:ℝ)^((k+1)^2)))*
      ‖acousticVectorInsert‖
    let S (k : ℕ) := ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm J k+
      K k*(Real.sqrt T*‖spatialSobolevTraceSize U k‖)
    ∀ w : List (Fin 3), w.length ≤ m →
      ‖X (w.map axis)‖ ≤ ((2:ℝ)^w.length*(3:ℝ)^(w.length+1)) *
        ((‖ContinuousLinearMap.mul ℝ ℝ‖*P^d)*S m) := by
  obtain ⟨d,hCap⟩ := exists_fixed_acousticFluxCoefficient_cap b a₀
  refine ⟨d,?_⟩
  intro T a R P hT hR hP m hm c γ f v u I τ hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLo
    J U hJ hU hJ₀ hU₀ D X M hX hM hProd₀ hD₀ K S w hw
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
  have hB' (s : I) : HasSpatialWeakDerivativesTo (m+2) (fun l => B l s) :=
    fun j e hj => hB s j e (by omega)
  have hPower := acoustic_inverseSoundPower_words_of_finite_background hP B hB' hB₀ hc hv hRange
  let Lmul := ContinuousLinearMap.mul ℝ ℝ
  let C := ‖Lmul‖*P^d
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg Lmul) (pow_nonneg (zero_le_two.trans hP) _)
  have hField (q : ℕ) (hq : q ≤ 2) (Y : List Space → TimeL2 T (HilbertSpatialL2 ℝ))
      (hY : HasTimeL2SpatialWeakDerivativesTo m Y) {N : ℝ} (hN : 0 ≤ N)
      (hYbd : ∀ j : List (Fin 3), j.length ≤ w.length → ‖Y (j.map axis)‖ ≤ N) :
      ∃ Z : List Space → TimeL2 T (HilbertSpatialL2 ℝ),
        HasTimeL2SpatialWeakDerivativesTo m Z ∧
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = Q q (p t) x * Y [] t x) ∧
        ‖Z (w.map axis)‖ ≤ ((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(C*N) := by
    have hQ := hPower q hq
    let A (s : I) (x : Space) := Lmul (Q q s x)
    have hA (s : I) : ContDiff ℝ ∞ (A s) := Lmul.contDiff.comp (hQ.1 s)
    have hAj := hQ.2.1.map Lmul hQ.1
    obtain ⟨M,Z,hM,hZ,hZ₀,hZS⟩ := exists_timeL2_spatialJets_of_finiteMultiplier_with_slices
      hT.le m A hA hAj Y hY
    have hOp (s : I) (j : List (Fin 3)) (hj : j.length ≤ w.length) : ‖M (j.map axis) s‖ ≤ C := by
      have hjm : (j.map axis).length ≤ m := by simpa only [List.length_map] using hj.trans hw
      have hbd : j.length ≤ b+1 := by omega
      have hq' : |(-(q:ℝ))| ≤ 3 := by
        rw [abs_neg,abs_of_nonneg (by positivity)]
        exact_mod_cast (show q ≤ 3 by omega)
      have hh := hCap hP c γ v hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLo s j hbd
      have he : (fun x => (c (s,x))^(-(q:ℝ))) = Q q s := by
        funext x
        dsimp only [Q]
        rw [Real.rpow_neg ((inv_pos.mpr (zero_lt_two.trans_le hP)).le.trans (hRange s x).1),
          Real.rpow_natCast,inv_pow]
      have hPt (x : Space) : ‖orderedDerivative (j.map axis) (A s) x‖ ≤ C := by
        have hb := (hh x).2.2.2 _ hq'
        rw [he] at hb
        rw [show A s = Lmul ∘ Q q s from rfl,
          orderedDerivative_map isOpen_univ _ Lmul (hQ.1 s).contDiffOn (mem_univ x)]
        exact (Lmul.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      have hMeas := (contDiffOn_univ.mp
        (orderedDerivative_contDiffOn isOpen_univ (j.map axis) (hA s).contDiffOn)).continuous.aestronglyMeasurable
        (μ := (volume : Measure Space))
      have hAE : ∀ᵐ x ∂(volume : Measure Space), ‖orderedDerivative (j.map axis) (A s) x‖ ≤ C :=
        Eventually.of_forall hPt
      exact spatialMultiplier_norm_le_of_ae_action (memLp_top_of_bound hMeas C hAE)
        (M (j.map axis) s) (hM _ hjm s) hC hAE
    refine ⟨Z,hZ,hZ₀,?_⟩
    exact norm_timeL2_orderedJetProduct_le_of_operatorBound (fun t l => M l (p t)) Y
      (Z (w.map axis)) w hC hN (Eventually.of_forall fun t j hj => hOp (p t) j hj) hYbd
      (hZS (w.map axis) (by simpa only [List.length_map] using hw))
  have hFx (j : List (Fin 3)) (hj : j.length ≤ w.length) :
      ‖F (j.map axis)‖ ≤ ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm J m := by
    have hJ' := norm_coordinateWord_le_weightedInverseSourceSobolevNorm J (hj.trans hw) j.get
    rw [List.ofFn_get] at hJ'
    exact (k₀.le_of_opNorm_le acousticScalarL2.norm_compLpL_le _).trans
      (mul_le_mul_of_nonneg_left hJ' (norm_nonneg _))
  have hS₁ : 0 ≤ ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm J m :=
    mul_nonneg (norm_nonneg _) (weightedInverseSourceSobolevNorm_nonneg _ _)
  have hS₂ : 0 ≤ K m*(Real.sqrt T*‖spatialSobolevTraceSize U m‖) := by dsimp only [K]; positivity
  obtain ⟨G,hG,hG₀,hGbd⟩ := hField 2 (by decide) F hF hS₁ hFx
  obtain ⟨V,hV,hV₀,hVbd⟩ := hField 1 (by decide) L hL hS₂
    (fun j hj => hLBound m le_rfl j (hj.trans hw))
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
  have hLength : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw
  rw [hX.eq_of_base (hG.add hV) hBase _ hLength hLength]
  change ‖G (w.map axis)+V (w.map axis)‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add hGbd hVbd).trans_eq ?_)
  dsimp only [S,C,Lmul]
  ring

end ChaplyginBlowup.Acoustic
