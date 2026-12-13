import ChaplyginBlowup.AcousticFinitePredecessorPressureData
import ChaplyginBlowup.AcousticFiniteRawFromBackground
import ChaplyginBlowup.AcousticFinitePressureFixedOrder
import ChaplyginBlowup.AcousticFiniteSoundSquareCoefficients
import ChaplyginBlowup.AcousticOriginalTraceOrderReadout
import ChaplyginBlowup.AcousticSoundEnergyTraceReadout
import ChaplyginBlowup.FixedContinuousSobolevMultiplier

/-! The first operation at a fixed base order is the pressure projection of
the actual forcing assembled from the preceding physical readout. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev Variational

set_option maxRecDepth 5000 in
set_option maxHeartbeats 23000000 in
/-- The pressure estimate in the fixed-order induction. All pressure
derivatives are constructed on the original weak mass equation, using
only the preceding order of the original source and physical fields. -/
theorem PhysicalInverseSpatialReadout.exists_fixed_predecessorPressure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n ≤ b →
    ∀ {c f f' γ β : SpaceTime → ℝ} {v X F J' : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f' J') (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E ≤ P^a₀ →
    ∀ (src : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let H (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => (c (t,x))⁻¹) H Y.source →
    let ρ₀ (t : ℝ) (x : Space) := (c (projIcc 0 T hT.le t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ₀ z.1)) z.2
    ∃ (hρ : ∀ t, MemLp (ρ₀ t) ∞ (volume : Measure Space))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T)) (base : spaceFirstL2 T)
      (Yp : AcousticFinitePressureSpatialData T n P⁻¹ ρ₀ hρ hD Y.source base),
      (ρ₀ =ᵐ[τ] fun t x => (c (t,x))⁻¹) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x)) ∧
      labelTimeSobolevNorm Yp.raw n ≤ P^d*(weightedInverseSourceSobolevNorm src n+prev.sobolevSize n) ∧
      labelTimeSobolevNorm Yp.gradient n ≤ P^d*(weightedInverseSourceSobolevNorm src n+prev.sobolevSize n) := by
  let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
    (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  let One := ContinuousLinearMap.id ℝ AcousticFibre
  let Id := ContinuousLinearMap.id ℝ Space
  obtain ⟨C₁,hC₁,hKineticCap⟩ := exists_soundPower_fixedDerivative_cap A One P₀
  obtain ⟨C₂,hC₂,hDensityCap⟩ := exists_soundPower_fixedDerivative_cap
    (EuclideanSpace.basisFun (Fin 3) ℝ) Id Id
  let e := Real.exp (8*((b:ℝ)+3)^3)
  have he := Real.exp_pos (8*((b:ℝ)+3)^3)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖One‖+‖Id‖+(C₁+C₂)*e) (by norm_num : (1:ℝ)<2)
  let aC := 4*(b+3)+a₀+k
  let dK := 2*b+aC+1
  let dP := b+((b+aC+1)*(1+2*b)+(aC+2))+1
  have rawEstimate (n : ℕ) := exists_finiteRawPressure_Sobolev_twoOrders_of_background A n a₀
  let dRaw (n : ℕ) := (rawEstimate n).choose
  let dR := ∑ n ∈ range (b+1), dRaw n
  obtain ⟨aR,haR⟩ := pow_unbounded_of_one_lt
    (Real.exp ((dR:ℝ)*((b:ℝ)+1)^4)) (by norm_num : (1:ℝ)<2)
  let d₀ := dR*(b+1)+aR+dK
  refine ⟨d₀+dP,?_⟩
  intro T P a R hT hP hR ha hTlow n hn c f f' γ β v X F J' G J Y prev I τ
    hCont hc hv hγ hRange Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ H hMass ρ₀ D
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hp (t : I) (x : Space) : 0 < c (t,x) := (inv_pos.mpr hP₀).trans_le (hRange t x).1
  let B := weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E
  let N := (3:ℝ)^(b+2)*B
  have hBack := pressureBackground_derivative_norms_of_SobolevTrace (b+2) Bg Γ E hBg hΓ
    hBg₀ hΓ₀ hv hc hγ
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hBack.1
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hNlow : N ≤ P^a₀ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (b+2)))
      (zero_le_one.trans hBack.1)).trans hLow
  let scale := P^(4*(b+3))*N
  have hScale₁ : 1 ≤ scale := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁) hN
  have hScale : scale ≤ P^(4*(b+3)+a₀) :=
    (mul_le_mul_of_nonneg_left hNlow (by positivity)).trans_eq (pow_add _ _ _).symm
  have hConst : ‖One‖+‖Id‖+(C₁+C₂)*e ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)
  have hCap (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hK : L+C*e ≤ P^k) :
      L+C*(P^(4*(b+3))*e*N) ≤ P^aC := calc
    _ = L+scale*(C*e) := by dsimp only [scale]; ring
    _ ≤ scale*L+scale*(C*e) := add_le_add (le_mul_of_one_le_left hL hScale₁) le_rfl
    _ = scale*(L+C*e) := (mul_add _ _ _).symm
    _ ≤ P^(4*(b+3)+a₀)*P^k := mul_le_mul hScale hK (add_nonneg hL (mul_nonneg hC he.le)) (by positivity)
    _ = _ := by rw [← pow_add]
  have hK₁ : ‖One‖+C₁*e ≤ P^k := le_trans (by nlinarith only [norm_nonneg Id,mul_nonneg hC₂.le he.le]) hConst
  have hK₂ : ‖Id‖+C₂*e ≤ P^k := le_trans (by nlinarith only [norm_nonneg One,mul_nonneg hC₁.le he.le]) hConst
  obtain ⟨hρ,hD,base,Yp,hρeq,hRawRep⟩ :=
    Y.exists_finitePressureData_of_preceding_spatial_fields (a := a) (R := R) (P := P)
      (f := f) (u := J.velocity) (F := F) (γ := γ) (zero_lt_one.trans_le hR) hP₀ n
      hCont hc hv hγ hRange Bg Γ
      (fun t l e hl => hBg t l e (hl.trans_le (by omega)))
      (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hBg₀ hΓ₀
      prev.velocity prev.acoustic src prev.velocity_spatial prev.acoustic_spatial
      prev.velocity_ae prev.acoustic_rep hSrc hSrc₀ hMass
  have hBgN : ∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Bg l t) :=
    fun t l s hl => hBg t l s (hl.trans_le (by omega))
  obtain ⟨W,hW₀,hW⟩ := Y.exists_kineticTraceJets_of_finite_spatial_background n (inv_pos.mpr hP₀)
    hc (fun t x => (hRange t x).1) Bg hBgN hBg₀ hv prev.acoustic prev.acoustic_spatial prev.acoustic_rep
  let K (t : I) (x : Space) := One+((c (t,x))^(-2:ℝ)-1) • P₀
  have hKinetic (t : I) : ContDiff ℝ ∞ (K t) := by
    let g (x : Space) := (c (t,x))^(-2:ℝ)-1
    let M := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀
    have hg : ContDiff ℝ ∞ g := ((hc t).rpow_const_of_ne (fun x => (hp t x).ne')).sub contDiff_const
    change ContDiff ℝ ∞ (fun x => One+M (g x))
    exact contDiff_const.add (M.contDiff.comp hg)
  have hKJets : HasContinuousBoundedSpatialDerivativesTo n K :=
    soundSquareMultiplier_finite_spatial_coefficients_of_background n (inv_pos.mpr hP₀)
      (Or.inr rfl) c v hc hv (fun t x => (hRange t x).1) Bg hBgN hBg₀ One P₀
  have hKRep (t : I) : ∀ᵐ x ∂(volume : Measure Space), W [] t x = K t x (prev.acoustic [] t x) := by
    rw [hW₀]
    exact Y.kineticTrace_eq_soundPowerMultiplier (prev.acoustic []) (fun t x => (hp t x).le)
      prev.acoustic_rep t
  have hKCap (w : List (Fin 3)) (hw : w.length ≤ n) (t : I) (x : Space) :
      ‖orderedDerivative (w.map axis) (K t) x‖ ≤ P^aC :=
    (hKineticCap hP (p := (-2:ℝ)) (by norm_num) b (fun x => c (t,x)) (hc t) (hRange t)
      hN₀ (hBack.2 t).2.1 w (hw.trans hn) x).trans (hCap C₁ ‖One‖ hC₁.le (norm_nonneg _) hK₁)
  have hDCap (w : List (Fin 3)) (hw : w.length ≤ n) : ∀ᵐ z ∂labelSlabMeasure T,
      ‖D (w.map axis) z‖ ≤ P^aC := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((ae_timeInterior T).and hρeq)] with z hz
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    have hOperator : densityOperator (ρ₀ z.1) =
        fun x => Id+((c (t,x))^(-1:ℝ)-1) • Id := by
      have hSlice : ρ₀ z.1 = fun x => (c (z.1,x))⁻¹ := hz.2
      rw [hSlice]
      funext x
      change (c (t,x))⁻¹ • Id = Id+((c (t,x))^(-1:ℝ)-1) • Id
      rw [Real.rpow_neg_one]
      let s : ℝ := (c (t,x))⁻¹
      calc
        s • Id = ((1:ℝ)+(s-1)) • Id := congrArg (fun q : ℝ => q • Id) (by ring)
        _ = (1:ℝ) • Id+(s-1) • Id := by
          let M := (ContinuousLinearMap.id ℝ ℝ).smulRight Id
          change M (1+(s-1)) = M 1+M (s-1)
          exact M.map_add 1 (s-1)
        _ = _ := by rw [one_smul]
    change ‖orderedDerivative (w.map axis) (densityOperator (ρ₀ z.1)) z.2‖ ≤ _
    rw [hOperator]
    exact (hDensityCap hP (p := (-1:ℝ)) (by norm_num) b (fun x => c (t,x)) (hc t) (hRange t)
      hN₀ (hBack.2 t).2.1 w (hw.trans hn) z.2).trans (hCap C₂ ‖Id‖ hC₂.le (norm_nonneg _) hK₂)
  have hOriginal := prev.traceNorms_le_sobolevSize n
  have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans hOriginal.1
  have hKineticNorm := norm_spatialSobolevTraceSize_le_of_fixedMultiplier K hKinetic hKJets
    (pow_nonneg hP₀.le aC) hKCap prev.acoustic W prev.acoustic_spatial hW hKRep
  have hKineticCost : (2:ℝ)^(2*n)*P^aC ≤ P^(2*b+aC) := calc
    _ ≤ P^(2*b)*P^aC := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ zero_le_two hP (2*n)).trans
        (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left 2 hn))) (pow_nonneg hP₀.le _)
    _ = _ := (pow_add P (2*b) aC).symm
  have hPair : ‖coupledSobolevTraceSize n prev.velocity W‖ ≤ P^dK*prev.sobolevSize n := calc
    _ ≤ ‖spatialSobolevTraceSize prev.velocity n‖+‖spatialSobolevTraceSize W n‖ := norm_coupledSobolevTraceSize_le _ _ _
    _ ≤ prev.sobolevSize n+P^(2*b+aC)*prev.sobolevSize n := add_le_add hOriginal.1
      (hKineticNorm.trans (mul_le_mul hKineticCost hOriginal.2 (norm_nonneg _) (by positivity)))
    _ ≤ _ := by
      dsimp only [dK]
      rw [pow_succ]
      calc
        _ ≤ P^(2*b+aC)*prev.sobolevSize n+P^(2*b+aC)*prev.sobolevSize n :=
          add_le_add (le_mul_of_one_le_left hPrev (one_le_pow₀ hP₁)) le_rfl
        _ = (P^(2*b+aC)*2)*prev.sobolevSize n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) hPrev
  have hRawEq : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x =
      weightedPressureBase a R v J.velocity F γ (t,x)+weightedPressureOperator a R c v (t,x)
        ((traceToLp hT.le (W []) t x).fst,(traceToLp hT.le (W []) t x).snd) := by
    rw [hW₀]
    filter_upwards [hRawRep,Y.kineticTrace_ae] with t ht hy
    filter_upwards [ht,hy] with x hx hY
    rw [hY]
    exact hx
  have hBN : 0 ≤ weightedInverseBackgroundSobolevNorm (n+2) Bg Γ E := by
    unfold weightedInverseBackgroundSobolevNorm
    positivity
  have hRawBudget : (3:ℝ)^(n+3)*weightedInverseBackgroundSobolevNorm (n+2) Bg Γ E ≤ P^a₀ :=
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (weightedInverseBackgroundSobolevNorm_monotone Bg Γ E (show n+2 ≤ b+2 by omega)) hBN (by positivity)).trans hLow
  have hRaw := ((rawEstimate n).choose_spec.2 hT hR hP ha (m := n) le_rfl (fun h => (lt_irrefl _ h).elim)
    Yp hRange hv hc hγ Bg Γ E (fun t l s hl => hBg t l s (hl.trans_le (by omega)))
    (fun t l s hl => hΓ t l s (hl.trans_le (by omega))) hBg₀ hΓ₀ hRawBudget hTlow
    prev.velocity W prev.velocity_spatial hW src hSrc prev.velocity_ae hSrc₀ hRawEq).1
  have hDR : dRaw n ≤ dR := Finset.single_le_sum (fun i _ => Nat.zero_le (dRaw i))
    (mem_range.mpr (Nat.lt_succ_of_le hn))
  have hRawExp : Real.exp ((dRaw n:ℝ)*((n:ℝ)+1)^4) ≤ P^aR :=
    (Real.exp_le_exp.mpr (mul_le_mul (by exact_mod_cast hDR)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn) 4)
      (by positivity) (by positivity))).trans (haR.le.trans (pow_le_pow_left₀ zero_le_two hP aR))
  have hRawLoss : P^(dRaw n*(n+1))*Real.exp ((dRaw n:ℝ)*((n:ℝ)+1)^4) ≤ P^(dR*(b+1)+aR) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul hDR (Nat.succ_le_succ hn))) hRawExp
      (Real.exp_pos _).le (by positivity)
  let F₀ := weightedInverseSourceSobolevNorm src n
  have hF₀ := weightedInverseSourceSobolevNorm_nonneg src n
  have hRawBound : labelTimeSobolevNorm Yp.raw n ≤ P^d₀*(F₀+prev.sobolevSize n) := calc
    _ ≤ _ := hRaw
    _ ≤ P^(dR*(b+1)+aR)*(F₀+P^dK*prev.sobolevSize n) := mul_le_mul hRawLoss
      (add_le_add le_rfl hPair) (add_nonneg hF₀ (norm_nonneg _)) (by positivity)
    _ ≤ P^(dR*(b+1)+aR)*(P^dK*(F₀+prev.sobolevSize n)) := by
      rw [mul_add (P^dK)]
      exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hF₀ (one_le_pow₀ hP₁)) le_rfl)
        (by positivity)
    _ = _ := by dsimp only [d₀]; rw [pow_add]; ring
  refine ⟨hρ,hD,base,Yp,hρeq,hRawRep,?_,?_⟩
  · exact hRawBound.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by omega))
      (add_nonneg hF₀ hPrev))
  · exact (Yp.gradient_fixedSobolev_le_pow hP hn hDCap).trans
      ((mul_le_mul_of_nonneg_left hRawBound (by positivity)).trans_eq (by
        rw [← mul_assoc,← pow_add]
        congr 2
        omega))

end ChaplyginBlowup.Acoustic
