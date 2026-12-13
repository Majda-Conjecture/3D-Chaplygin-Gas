import ChaplyginBlowup.ClosedSlabParity
import ChaplyginBlowup.PhysicalWeightSlabBound
import ChaplyginBlowup.CoupledFiniteBackgroundInverse
import ChaplyginBlowup.CoupledLowOrderPolynomialCost
import ChaplyginBlowup.OriginalCoupledAcousticDriveL2
import ChaplyginBlowup.OriginalWeightedFlowPullback
import ChaplyginBlowup.WeightedCoupledZeroOrderReadout

/-! The actual finite-regularity coupled inverse supplies the weighted
zero-order solution for the two original forces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Interval

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxRecDepth 5200 in
set_option maxHeartbeats 23000000 in
/-- Unweighted and weighted solves on the same physical background, with
the norm bound and source membership for the subsequent spatial recursion. -/
theorem exists_weightedCoupledZeroOrderReadout_on_physical_slab_with_reflection (a₀ : ℕ)
    {d D ν Cinv κ₀ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hc₀ : 0 < c₀) :
    ∃ (ε C : ℝ) (dZero : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) {κ : ℝ} (_hEffective : κ₀ ≤ κ) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ z, 0 < c' z) →
        (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) → (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ V₀) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → 0 < R →
        ∀ {cap : ℝ}, 0 ≤ cap →
        (∀ᵐ z ∂σ, ‖v' z‖+max (|c' z|^3) |(c' z)⁻¹| ≤ cap) →
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        T⁻¹ ≤ Plo^a₀ → Real.sqrt T ≤ Plo^a₀ → a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • Fext z) 2 σ →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) ∧
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          (∀ (_hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c t (-x) = c t x) q,
            soundTraceReflection T (L q) = L (soundSlabReflection T q)) ∧
          acousticScalarL2 (L Dsrc (leftEndpoint hT.le)) = 0 ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
              (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
            (H : V) (base : PhysicalInverseSpatialReadout S Yac 0),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            MemLp (fun z => c' z^2*(D' z).fst) 2 σ ∧
            MemLp (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity) 2 σ ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ
              (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H S.velocity Yac.source.q ∧
            IsMassSource τ (fun t x => ρ (t,x))
              (fun z => weightedPressureBase aWt R v' S.velocity Fext γ z+
                weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) Yac.source ∧
            WeakBalanceOn (Ioo 0 T) Yac.state.p
              (fun z => vectorFlux (c' z) (v' z) (Yac.state.q z) (Yac.state.p z))
              (fun z => weightedScalarBase aWt R c' f S.velocity z+
                weightedScalarOperator aWt R c' γ v' z (Yac.state.p z,Yac.state.q z)) ∧
            base.sobolevSize 0 ≤ Plo^dZero*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨ε,C,hε,hC,hInvSolve⟩ := exists_coupledEnergyInverse_on_physical_slab_withDensity_and_reflection hd hD hν hSubsonic hInv hκ₀ hc₀
  let aOne := max 1 a₀*13
  let aTwo := max 1 aOne*15
  obtain ⟨dZero,hZero⟩ := exists_weightedCoupledZeroOrderReadout_from_soundSource_with_weakPair_of_max_with_reflection aTwo
  refine ⟨ε,C,dZero,hε,hC,?_⟩
  intro T hT κ hEffective c v X Y O U a b c' v' ρ γ τ σ μ F V P I hCs hVs hSpatial mc mv hSoundPos hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax K M Kd
    B hBm hMono hB hDt hDx hDensity hEnv r n Rγ hn hγint ell hMargin J₀ S₀ I₀
    Plo aWt R hPlo haWt hR cap hRadCap hWCap hSmall hTinv hTSqrt haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrc hf hF
  have hHalf (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun x => ρ (t,x)) x| ≤ 1/2 :=
    (hDensity t).mono fun _ hz => hz.trans annularDensityThreshold_le_half
  refine ⟨hDensity,?_⟩
  have hP₁ : 1 ≤ Plo := one_le_two.trans hPlo
  have hP₀ : 0 ≤ Plo := zero_le_one.trans hP₁
  have hDpos := hd.trans_le hD
  have ha : 0 < a := inv_pos.mpr hDpos
  have hb : 0 ≤ b := (inv_pos.mpr hd).le
  have hKv₀ : 0 ≤ (Kv:ℝ) := Kv.coe_nonneg
  have hK₀ : 0 ≤ K := mul_nonneg zero_le_two hKv₀
  have hM₀ : 0 ≤ M := add_nonneg hK₀ hKγ
  have hKd₀ : 0 ≤ Kd := add_nonneg hKv₀ (div_nonneg hKγ zero_le_two)
  have hEll : 0 ≤ ell := mul_nonneg (div_nonneg hT.le Real.pi_pos.le) (Real.exp_pos _).le
  have hκ : 0 < κ := hκ₀.trans_le hEffective
  have hρpos (z : SpaceTime) : 0 < ρ z := inv_pos.mpr (hSoundPos z)
  have hMassCost : 0 ≤ P := massEstimateConstant_pos.le
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hJ₀ : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  have hI₀ : 0 ≤ I₀ := by dsimp only [I₀]; positivity
  have hPowOne : 1 ≤ Plo^a₀ := one_le_pow₀ hP₁
  have hSqrtBound {z : ℝ} (hz : z ≤ Plo^a₀) : Real.sqrt z ≤ Plo^a₀ :=
    Real.sqrt_le_iff.mpr ⟨pow_nonneg hP₀ _,hz.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hPowOne (show (1:ℕ) ≤ 2 by decide))⟩
  have hSqrtMass := hSqrtBound haInv
  have hSqrtHi := hSqrtBound hbCap
  obtain ⟨hJPoly,hSPoly⟩ := coupledComponentTraceCosts_le_pow a₀ hPlo hT.le ha hκ hKv₀ hKd₀ hC.le
    hc₀ massEstimateConstant_pos.le C₀.coe_nonneg hTSqrt hSqrtMass hκInv hExp hKvCap hKdCap hCCap
    hMinCap hPCap hC₀Cap
  have h01 : a₀ ≤ aOne := (le_max_right 1 a₀).trans (by dsimp only [aOne]; omega)
  have h12 : aOne ≤ aTwo := (le_max_right 1 aOne).trans (by dsimp only [aTwo]; omega)
  have hPow01 : Plo^a₀ ≤ Plo^aOne := pow_le_pow_right₀ hP₁ h01
  have hPow02 : Plo^a₀ ≤ Plo^aTwo := pow_le_pow_right₀ hP₁ (h01.trans h12)
  obtain ⟨hQPoly,hIPoly⟩ := coupledOperatorCosts_le_pow aOne hPlo hT.le ha hb hκ hM₀ hK₀ hEll hS₀ hJ₀
    (hTSqrt.trans hPow01) (hSqrtMass.trans hPow01) (hSqrtHi.trans hPow01) (hMCap.trans hPow01)
    (hKCap.trans hPow01) (hellCap.trans hPow01) (hκInv.trans hPow01) hSPoly hJPoly
  obtain ⟨J,F₀,Q,G,hG,hQNorm,hKine,hF₀,hGReflection,hUnweighted⟩ := hInvSolve hT hEffective c v X Y O U hCs hVs hSpatial mc mv hSoundPos hMin
    hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv hRange hOdd hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY
    hXs hYs flow mass hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax B hBm hMono hB hDt hDx hDensity hEnv hn hγint hMargin
  let W := Ioo 0 T ×ˢ (univ : Set Space)
  have hWm : MeasurableSet W := measurableSet_Ioo.prod MeasurableSet.univ
  have hWo : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hWU : W ⊆ U := fun z hz => hIU ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hσ : slabVolume T = σ := slabVolume_eq_prod T
  have hζ : ∀ᵐ z ∂slabVolume T, z ∈ W := ae_restrict_mem hWm
  have hWρ (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : a ≤ ρ (t,x) ∧ ρ (t,x) ≤ b := by
    obtain ⟨hLo,hHi,_⟩ := hRange t (Ioo_subset_Icc_self ht) x
    exact ⟨inv_anti₀ (hd.trans_le hLo) hHi,inv_anti₀ hd hLo⟩
  have hVol := slabVolume_le_massMeasure ha (hζ.mono fun z hz => (hWρ z.1 hz.1 z.2).1)
  have hDensitySlices : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)) :=
    fun t ht => ((hSpatial t (Ioo_subset_Icc_self ht)).1.inv (fun x => (hSoundPos (t,x)).ne')).continuous
  have hρMeas : Measurable ρ := mc.inv
  have hρDiff : ContDiffOn ℝ 2 ρ U := hCs.inv (fun z _ => (hSoundPos z).ne')
  obtain ⟨hPres,hWM,hWpos,Lpull,hPull⟩ := exists_normalisedSlabFlowData_of_contDiffTwo
    hO hU hX hXm hYm hVs hρDiff.continuousOn hρMeas (fun z _ => hρpos z) hMap hFlow hX₀ hIO hIU hInvXY
  have hC₃ : MemLp (fun z => c' z^3) ⊤ (slabVolume T) := by
    apply memLp_top_of_bound (mc.pow_const 3).aestronglyMeasurable ((C₀:ℝ)^3)
    filter_upwards [hζ] with z hz
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC₀ z.1 (Ioo_subset_Icc_self hz.1) z.2) 3
  have hV : MemLp v' ⊤ (slabVolume T) :=
    memLp_top_of_bound mv.aestronglyMeasurable _ (hζ.mono fun z hz => hV₀ z.1 (Ioo_subset_Icc_self hz.1) z.2)
  have hDvb : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v' z‖ ≤ M := hζ.mono fun z hz => by
    have hf : ‖velocityJacobian v' z‖ ≤ (Kv:ℝ) := hKv z.1 (Ioo_subset_Icc_self hz.1) z.2
    dsimp only [M,K]
    linarith only [hf,hKv₀,hKγ]
  have hDv : MemLp (velocityJacobian v') ⊤ (slabVolume T) :=
    memLp_top_of_bound ((velocityJacobian_contDiffOn_one_of_two hWo (hVs.mono hWU)).continuousOn.aestronglyMeasurable hWm) M hDvb
  have hγb : ∀ᵐ z ∂slabVolume T, |γ z| ≤ Kγ := by
    filter_upwards [hζ] with z hz
    have he := hγmax z.1 (Ioo_subset_Icc_self hz.1) (Y z)
    change |γ (z.1,X (z.1,Y z))| ≤ Kγ at he
    rwa [(hInvXY z.1 (Ioo_subset_Icc_self hz.1) z.2).1] at he
  have hγc := relativeMassResidual_contDiffOn_one_of_two hWo (hρDiff.mono hWU) (hVs.mono hWU)
    (fun z _ => (hρpos z).ne')
  have hγm : AEStronglyMeasurable γ (slabVolume T) := hγc.continuousOn.aestronglyMeasurable hWm
  have hGammaTop : MemLp γ ⊤ (slabVolume T) :=
    memLp_top_of_bound hγm _ (hγb.mono fun z hz => (Real.norm_eq_abs _).trans_le hz)
  have hρcap : ∀ᵐ z ∂σ, |(c' z)⁻¹| ≤ b := by
    rw [← hσ]
    exact hζ.mono fun z hz => (abs_of_pos (hρpos z)).trans_le (hWρ z.1 hz.1 z.2).2
  have hmWeight := physicalWeightError_aestronglyMeasurable aWt hR mc (μ := σ) mv.aestronglyMeasurable
  have hOrd (D : F) : acousticScalarL2 (G D (leftEndpoint hT.le)) = 0 ∧
      let Z := jointEnergyTrace hT.le (G D)
      IsWeakChaplyginPair T c' v' (fun z => (D z).fst) (fun z => (D z).snd)
        (fun z => (Z z).fst) (fun z => (Z z).snd) ∧
      ∃ Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D z).fst)
          (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D) (J (Q D)).velocity),
        (Q D : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ D z-velocitySkew v' z (Yac.state.q z)) ∧
        (Z : SpaceTime → AcousticFibre) =ᵐ[σ]
          (fun z => energyPairMap (Yac.state.p z,(J (Q D)).velocity z+Yac.state.q z)) := by
    obtain ⟨hInitial,hWeak,Yac,hQ,hZ,_⟩ := hUnweighted D
    exact ⟨hInitial,hWeak,Yac,hQ,hZ⟩
  have hcS (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => c' (t,x)) := (hSpatial t t.property).1
  have hvS (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => v' (t,x)) := (hSpatial t t.property).2
  have hSound (t : Icc (0:ℝ) T) (x : Space) : c₀ ≤ c' (t,x) ∧ |c' (t,x)| ≤ C₀ :=
    ⟨hMin t t.property x,hC₀ t t.property x⟩
  have hQBound : ‖Q‖ ≤ Plo^aTwo := hQNorm.trans hQPoly
  obtain ⟨Dsrc,E,L,hDsrc,hD',hL,hLReflection,hInitial,hPhysical,Yac,H,hSame,hH,hLabel,hMom,hPressure,hScalar,base,hBase⟩ :=
    hZero hT haWt hR hRadCap hI₀ ha hM₀ hKcurv (hVs.mono hWU) (hCs.mono hWU)
      hV hDv hC₃ hmWeight hWCap hSmall (fun t ht x => (hWρ t ht x).1) hρMeas.aemeasurable hHalf
      hPres hWM hWpos Lpull hPull hDvb hCurv J F₀ Q G hG hF₀ hOrd mc hρcap hf hF
      hPlo hEll hκ hb (inv_nonneg.mpr ha.le) hKγ hDensitySlices hWρ hVol hγm hγb hKine
      hc₀ C₀.coe_nonneg hSound hcS hvS Bg hBg hBg₀ src hSrc
      (hTinv.trans hPow02) (haInv.trans hPow02) (hκInv.trans hPow02) hIPoly (haInv.trans hPow02)
      (hKγCap.trans hPow02) (hbCap.trans hPow02) (hellCap.trans hPow02) (hC₀Cap.trans hPow02)
      ((abs_of_nonneg hb).trans_le (hbCap.trans hPow02)) hQBound
  let D' := Dsrc+E (L Dsrc)
  have hCS : ∀ᵐ z ∂σ, |c' z| ≤ (C₀:ℝ) := by
    rw [← hσ]
    exact hζ.mono fun z hz => hC₀ z.1 (Ioo_subset_Icc_self hz.1) z.2
  obtain ⟨hFmem,hJmem⟩ := originalCoupledAcousticDrive_memLp ha mc hCS
    (hζ.mono fun z hz => (hWρ z.1 hz.1 z.2).1) hDv hGammaTop D' (F₀ D') (J (Q D')).velocity
  have hVelSlice (x : Space) : ContinuousOn (fun t => v' (t,x)) (Icc 0 T) :=
    hVs.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hIU ⟨ht,mem_univ x⟩)
  have hVelReflection (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : v' (t,-x) = -v' (t,x) :=
    eqOn_Icc_of_eqOn_Ioo_of_continuousOn hT (hVelSlice (-x)) (hVelSlice x).neg
      (fun s hs => hOdd s hs x) ht
  have hReflection (hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c t (-x) = c t x) :=
    hLReflection hcEven hVelReflection (hGReflection (fun t ht => hcEven t (Ioo_subset_Icc_self ht)))
  exact ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hReflection,hInitial,hPhysical,Yac,H,base,hSame,hFmem,hJmem,hH,hLabel,hMom,hPressure,hScalar,hBase⟩

set_option maxRecDepth 5200 in
set_option maxHeartbeats 23000000 in
/-- Unweighted and weighted solves on the same physical background, with
the norm bound and source membership for the subsequent spatial recursion. -/
theorem exists_weightedCoupledZeroOrderReadout_on_physical_slab (a₀ : ℕ)
    {d D ν Cinv κ₀ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hc₀ : 0 < c₀) :
    ∃ (ε C : ℝ) (dZero : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) {κ : ℝ} (_hEffective : κ₀ ≤ κ) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ z, 0 < c' z) →
        (∀ t ∈ Icc 0 T, ∀ x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t ∈ Icc 0 T, ∀ x, |c t x| ≤ C₀) → (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ V₀) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → 0 < R →
        ∀ {cap : ℝ}, 0 ≤ cap →
        (∀ᵐ z ∂σ, ‖v' z‖+max (|c' z|^3) |(c' z)⁻¹| ≤ cap) →
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        T⁻¹ ≤ Plo^a₀ → Real.sqrt T ≤ Plo^a₀ → a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • Fext z) 2 σ →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) ∧
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          acousticScalarL2 (L Dsrc (leftEndpoint hT.le)) = 0 ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
              (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
            (H : V) (base : PhysicalInverseSpatialReadout S Yac 0),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            MemLp (fun z => c' z^2*(D' z).fst) 2 σ ∧
            MemLp (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity) 2 σ ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ
              (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H S.velocity Yac.source.q ∧
            IsMassSource τ (fun t x => ρ (t,x))
              (fun z => weightedPressureBase aWt R v' S.velocity Fext γ z+
                weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) Yac.source ∧
            WeakBalanceOn (Ioo 0 T) Yac.state.p
              (fun z => vectorFlux (c' z) (v' z) (Yac.state.q z) (Yac.state.p z))
              (fun z => weightedScalarBase aWt R c' f S.velocity z+
                weightedScalarOperator aWt R c' γ v' z (Yac.state.p z,Yac.state.q z)) ∧
            base.sobolevSize 0 ≤ Plo^dZero*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨ε,C,dZero,hε,hC,h⟩ := exists_weightedCoupledZeroOrderReadout_on_physical_slab_with_reflection a₀ hd hD hν hSubsonic hInv hκ₀ hc₀
  refine ⟨ε,C,dZero,hε,hC,?_⟩
  intro T hT κ hEffective c v X Y O U a b c' v' ρ γ τ σ μ F V P I hCs hVs hSpatial mc mv hSoundPos hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax K M Kd
    B hBm hMono hB hDt hDx hDensity hEnv r n Rγ hn hγint ell hMargin J₀ S₀ I₀
    Plo aWt R hPlo haWt hR cap hRadCap hWCap hSmall hTinv hTSqrt haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrc hf hF
  obtain ⟨hDensity',J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,_,hInitial,hPhysical,Yac,H,base,
    hSame,hFmem,hJmem,hH,hLabel,hMom,hPressure,hScalar,hBase⟩ :=
    h hT hEffective c v X Y O U hCs hVs hSpatial mc mv hSoundPos hMin
      hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv hRange hOdd
      hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
      hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax B hBm hMono hB hDt hDx hDensity hEnv hn hγint hMargin
      hPlo haWt hR hRadCap hWCap hSmall hTinv hTSqrt haInv hbCap hκInv hExp hKvCap hKdCap
      hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap Bg hBg hBg₀ src hSrc hf hF
  exact ⟨hDensity',J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hInitial,hPhysical,Yac,H,base,
    hSame,hFmem,hJmem,hH,hLabel,hMom,hPressure,hScalar,hBase⟩

set_option maxRecDepth 7500 in
set_option maxHeartbeats 18000000 in
theorem exists_weightedCoupledZeroOrderReadout_on_finiteSoundSlab_of_weight_bound (a₀ : ℕ)
    {d D ν Cinv κ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ (ε C : ℝ) (dZero : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ∀ (_hc : ∀ t, ContDiff ℝ 1 (c t)) (_hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ t x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t x, |c t x| ≤ C₀) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → 0 < R →
        ∀ {cap : ℝ}, 0 ≤ cap →
        (∀ᵐ z ∂σ, ‖v' z‖+max (|c' z|^3) |(c' z)⁻¹| ≤ cap) →
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        T⁻¹ ≤ Plo^a₀ → Real.sqrt T ≤ Plo^a₀ → a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • Fext z) 2 σ →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) ∧
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          acousticScalarL2 (L Dsrc (leftEndpoint hT.le)) = 0 ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
              (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
            (H : V) (base : PhysicalInverseSpatialReadout S Yac 0),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            MemLp (fun z => c' z^2*(D' z).fst) 2 σ ∧
            MemLp (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity) 2 σ ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ
              (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H S.velocity Yac.source.q ∧
            IsMassSource τ (fun t x => ρ (t,x))
              (fun z => weightedPressureBase aWt R v' S.velocity Fext γ z+
                weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) Yac.source ∧
            WeakBalanceOn (Ioo 0 T) Yac.state.p
              (fun z => vectorFlux (c' z) (v' z) (Yac.state.q z) (Yac.state.p z))
              (fun z => weightedScalarBase aWt R c' f S.velocity z+
                weightedScalarOperator aWt R c' γ v' z (Yac.state.p z,Yac.state.q z)) ∧
            base.sobolevSize 0 ≤ Plo^dZero*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨ε,C,dZero,hε,hC,h⟩ := exists_weightedCoupledZeroOrderReadout_on_physical_slab a₀ hd hD hν hSubsonic hInv hκ hc₀
  refine ⟨ε,C,dZero,hε,hC,?_⟩
  intro T hT c v X Y O U a b c' v' ρ γ τ σ μ F V P I _ _ hCs hVs hSpatial mc mv hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv
  exact h hT (le_refl κ) c v X Y O U hCs hVs hSpatial mc mv (fun z => hc₀.trans_le (hMin z.1 z.2))
    (fun t _ x => hMin t x) (fun t _ x => hC₀ t x) (fun t _ x => hV₀ t x)
    (fun t _ x => hKc t x) (fun t _ x => hKv t x)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 15000000 in
theorem exists_weightedCoupledZeroOrderReadout_on_finiteSoundSlab_with_weakPair_withDensity (a₀ : ℕ)
    {d D ν Cinv κ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ (ε C : ℝ) (dZero : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ∀ (_hc : ∀ t, ContDiff ℝ 1 (c t)) (_hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ t x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t x, |c t x| ≤ C₀) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → 0 < R →
        let cap := (V₀:ℝ)+(C₀:ℝ)^3+b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        T⁻¹ ≤ Plo^a₀ → Real.sqrt T ≤ Plo^a₀ → a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • Fext z) 2 σ →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) ∧
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          acousticScalarL2 (L Dsrc (leftEndpoint hT.le)) = 0 ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
              (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
            (H : V) (base : PhysicalInverseSpatialReadout S Yac 0),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            MemLp (fun z => c' z^2*(D' z).fst) 2 σ ∧
            MemLp (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity) 2 σ ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ
              (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H S.velocity Yac.source.q ∧
            IsMassSource τ (fun t x => ρ (t,x))
              (fun z => weightedPressureBase aWt R v' S.velocity Fext γ z+
                weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) Yac.source ∧
            WeakBalanceOn (Ioo 0 T) Yac.state.p
              (fun z => vectorFlux (c' z) (v' z) (Yac.state.q z) (Yac.state.p z))
              (fun z => weightedScalarBase aWt R c' f S.velocity z+
                weightedScalarOperator aWt R c' γ v' z (Yac.state.p z,Yac.state.q z)) ∧
            base.sobolevSize 0 ≤ Plo^dZero*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨ε,C,dZero,hε,hC,h⟩ :=
    exists_weightedCoupledZeroOrderReadout_on_finiteSoundSlab_of_weight_bound a₀ hd hD hν hSubsonic hInv hκ hc₀
  refine ⟨ε,C,dZero,hε,hC,?_⟩
  intro T hT c v X Y O U a b c' v' ρ γ τ σ μ F V P I hc hv hCs hVs hSpatial mc mv hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax K M Kd
    B hBm hMono hB hDt hDx hDensity hEnv r n Rγ hn hγint ell hMargin J₀ S₀ I₀
    Plo aWt R hPlo haWt hR cap hSmall
  have hCap₀ : 0 ≤ cap := by
    change 0 ≤ (V₀:ℝ)+(C₀:ℝ)^3+d⁻¹
    positivity
  have hCap : ∀ᵐ z ∂σ, ‖v' z‖+max (|c' z|^3) |(c' z)⁻¹| ≤ cap :=
    physicalWeightBound_of_global_caps (c := c') (v := v') hd
      (fun t ht x => (hRange t ht x).1) hC₀ hV₀
  exact h hT c v X Y O U hc hv hCs hVs hSpatial mc mv hMin hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax
    B hBm hMono hB hDt hDx hDensity hEnv hn hγint hMargin hPlo haWt hR hCap₀ hCap hSmall

set_option maxRecDepth 5200 in
set_option maxHeartbeats 15000000 in
theorem exists_weightedCoupledZeroOrderReadout_on_finiteSoundSlab_with_weakPair (a₀ : ℕ)
    {d D ν Cinv κ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ (ε C : ℝ) (dZero : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ∀ (_hc : ∀ t, ContDiff ℝ 1 (c t)) (_hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ t x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t x, |c t x| ≤ C₀) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → 0 < R →
        let cap := (V₀:ℝ)+(C₀:ℝ)^3+b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        T⁻¹ ≤ Plo^a₀ → Real.sqrt T ≤ Plo^a₀ → a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • Fext z) 2 σ →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold) ∧
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          acousticScalarL2 (L Dsrc (leftEndpoint hT.le)) = 0 ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
              (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
            (H : V) (base : PhysicalInverseSpatialReadout S Yac 0),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            MemLp (fun z => c' z^2*(D' z).fst) 2 σ ∧
            MemLp (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity) 2 σ ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ
              (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H S.velocity Yac.source.q ∧
            IsMassSource τ (fun t x => ρ (t,x))
              (fun z => weightedPressureBase aWt R v' S.velocity Fext γ z+
                weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) Yac.source ∧
            WeakBalanceOn (Ioo 0 T) Yac.state.p
              (fun z => vectorFlux (c' z) (v' z) (Yac.state.q z) (Yac.state.p z))
              (fun z => weightedScalarBase aWt R c' f S.velocity z+
                weightedScalarOperator aWt R c' γ v' z (Yac.state.p z,Yac.state.q z)) ∧
            base.sobolevSize 0 ≤ Plo^dZero*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨εSolve,C,dZero,hεSolve,hC,hInverse⟩ :=
    exists_weightedCoupledZeroOrderReadout_on_finiteSoundSlab_with_weakPair_withDensity a₀ hd hD hν hSubsonic hInv hκ hc₀
  let ε := min εSolve (c₀*annularDensityThreshold)
  have hε : 0 < ε := lt_min hεSolve (mul_pos hc₀ annularDensityThreshold_pos)
  refine ⟨ε,C,dZero,hε,hC,?_⟩
  intro T hT c v X Y O U a b c' v' ρ γ τ σ μ F V P I hc hv hCs hVs hSpatial mc mv hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax K M Kd
    B hBm hMono hB hDt hDx hEnv r n Rγ hn hγint ell hMargin J₀ S₀ I₀
    Plo aWt R hPlo haWt hR cap hSmall hTinv hTSqrt haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrc hf hF
  have hnSolve : n ≤ ENNReal.ofReal εSolve := hn.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hB₁ : eLpNorm B 1 r ≤ ENNReal.ofReal (c₀*annularDensityThreshold) :=
    (le_add_of_nonneg_right (by positivity)).trans (hn.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hDensity (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun x => ρ (t,x)) x| ≤ annularDensityThreshold :=
    Eventually.of_forall (annular_density_of_sound_radial_L1 hc₀ (hMin t) (hc t) hBm hB
      (fun x => (hDx t x).1) hB₁)
  exact hInverse hT c v X Y O U hc hv hCs hVs hSpatial mc mv hMin hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass hKγ hKcurv hk hCurv hQuad
    Bγ hBγ hγpath hγmax B hBm hMono hB hDt (fun t _ => hDx t) hDensity hEnv hnSolve hγint hMargin
    hPlo haWt hR hSmall hTinv hTSqrt haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap Bg hBg hBg₀ src hSrc hf hF

set_option maxRecDepth 5200 in
set_option maxHeartbeats 15000000 in
theorem exists_weightedCoupledZeroOrderReadout_on_finiteSoundSlab (a₀ : ℕ)
    {d D ν Cinv κ c₀ : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSubsonic : ν < 1)
    (hInv : 0 < Cinv) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ (ε C : ℝ) (dZero : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
        (X Y : SpaceTime → Space) (O U : Set SpaceTime),
        let a := D⁻¹
        let b := d⁻¹
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let γ := relativeMassResidual ρ v'
        let Ω := velocitySkew v'
        let A (z : SpaceTime) := velocityJacobian v' z+velocityJacobian v' z -
          (γ z/2) • (1:Space →L[ℝ] Space) - (γ z/2) • (1:Space →L[ℝ] Space)
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let I := Icc 0 T ×ˢ (univ : Set Space)
        ∀ (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 2 c' U → ContDiffOn ℝ 2 v' U →
        (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' → (∀ t x, c₀ ≤ c t x) →
        ∀ {C₀ V₀ Kc Kv : ℝ≥0}, (∀ t x, |c t x| ≤ C₀) → (∀ t x, ‖v t x‖ ≤ V₀) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        FlowSpatialFamily T X v' → MassSpatialFamily T X v' ρ →
        ∀ {Kγ Kcurv k : ℝ}, 0 ≤ Kγ → 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        ∀ (Bγ : ℝ → ℝ), IntervalIntegrable Bγ volume 0 T →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Bγ t) →
        (∀ t ∈ Icc 0 T, ∀ x, |γ (flowLift X (t,x))| ≤ Kγ) →
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|γ z| ≤ B ‖z.2‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        let Rγ := ∫ t in 0..T, Bγ t
        n ≤ ENNReal.ofReal ε → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        κ ≤ 1-k*ell^2 →
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → 0 < R →
        (∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => ρ (t,x)) x| ≤ 1/2) →
        let cap := (V₀:ℝ)+(C₀:ℝ)^3+b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        T⁻¹ ≤ Plo^a₀ → Real.sqrt T ≤ Plo^a₀ → a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κ⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → c₀⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
          energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • Fext z) 2 σ →
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          acousticScalarL2 (L Dsrc (leftEndpoint hT.le)) = 0 ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
              (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
            (H : V) (base : PhysicalInverseSpatialReadout S Yac 0),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            MemLp (fun z => c' z^2*(D' z).fst) 2 σ ∧
            MemLp (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity) 2 σ ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ (fun z => ⟪v' z,conjugatingLogGradient aWt R z.2⟫) H 0 S.displacement ∧
            IsMassSource τ (fun t x => ρ (t,x))
              (fun z => weightedPressureBase aWt R v' S.velocity Fext γ z+
                weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) Yac.source ∧
            WeakBalanceOn (Ioo 0 T) Yac.state.p
              (fun z => vectorFlux (c' z) (v' z) (Yac.state.q z) (Yac.state.p z))
              (fun z => weightedScalarBase aWt R c' f S.velocity z+
                weightedScalarOperator aWt R c' γ v' z (Yac.state.p z,Yac.state.q z)) ∧
            base.sobolevSize 0 ≤ Plo^dZero*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨ε,C,dZero,hε,hC,hInverse⟩ :=
    exists_weightedCoupledZeroOrderReadout_on_finiteSoundSlab_with_weakPair a₀ hd hD hν hSubsonic hInv hκ hc₀
  refine ⟨ε,C,dZero,hε,hC,?_⟩
  intro T hT c v X Y O U a b c' v' ρ γ Ω A τ σ μ F V P I hc hv hCs hVs hSpatial mc mv hMin
    C₀ V₀ Kc Kv hC₀ hV₀ hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass
    Kγ Kcurv k hKγ hKcurv hk hCurv hQuad Bγ hBγ hγpath hγmax K M Kd
    B hBm hMono hB hDt hDx hEnv r n Rγ hn hγint ell hMargin J₀ S₀ I₀
    Plo aWt R hPlo haWt hR _ cap hSmall hTinv hTSqrt haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrc hf hF
  obtain ⟨_,J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hInitial,_,Yac,H,base,hSame,hFmem,hJmem,hH,hLabel,_,hPressure,hScalar,hBase⟩ :=
    hInverse hT c v X Y O U hc hv hCs hVs hSpatial mc mv hMin hC₀ hV₀ hKc hKv hLc hLv hLdc hLdv hRange hOdd
      hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs flow mass hKγ hKcurv hk hCurv hQuad
      Bγ hBγ hγpath hγmax B hBm hMono hB hDt hDx hEnv hn hγint hMargin
      hPlo haWt hR hSmall hTinv hTSqrt haInv hbCap hκInv hExp hKvCap hKdCap
      hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap Bg hBg hBg₀ src hSrc hf hF
  exact ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hInitial,Yac,H,base,hSame,hFmem,hJmem,hH,hLabel,hPressure,hScalar,hBase⟩

end ChaplyginBlowup.Acoustic
