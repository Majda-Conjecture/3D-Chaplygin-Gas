import ChaplyginBlowup.ManuscriptRecursionFromEffectiveCurvature
import ChaplyginBlowup.ClosedBackgroundResidualSlices
import ChaplyginBlowup.ClosedSlabMomentumFarField
import ChaplyginBlowup.PhysicalClosedSlabEssentialBounds
import ChaplyginBlowup.ManuscriptStepOnOriginalForcing

/-! Use the actual weighted joint forcing and its top-order Fourier data
as the input to the same physical Neumann solution. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Interval RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxRecDepth 7500 in
set_option maxHeartbeats 32000000 in
/-- The finite same-solution estimate, with the entire force array constructed
from the four components of one original weighted spacetime source. -/
theorem exists_manuscriptRecursion_of_original_fourier_force
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧ 1 ≤ dHigh ∧
      ∀ {T : ℝ} (hT : 0 < T) {κeff : ℝ} (_hEffective : κ₀ ≤ κeff) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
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
        ∀ (_soundPath : ClosedBackgroundSobolevPath hT c' 1)
          (_velocityPath : ClosedBackgroundSobolevPath hT v' 0),
        Measurable c' → Measurable v' →
        ∀ {cExt : ℝ}, 0 < cExt → (∀ t x, cExt ≤ c t x) →
        ∀ {CExt VExt KcExt KvExt : ℝ≥0}, (∀ t x, |c t x| ≤ CExt) → (∀ t x, ‖v t x‖ ≤ VExt) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ KcExt) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ KvExt) →
        let C₀ : ℝ≥0 := ⟨D,hd.le.trans hD⟩
        let Kv : ℝ≥0 := ⟨lpNorm (velocityJacobian v') ⊤ (slabVolume T),lpNorm_nonneg⟩
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        IsOpen O → IsOpen U → I ⊆ O → I ⊆ U →
        ContDiffOn ℝ 2 X O → Measurable X → ContinuousOn Y I → Measurable Y →
        MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v' ∘ flowLift X) O →
        (∀ x,X (0,x) = x) →
        (∀ t ∈ Icc 0 T, ∀ x,X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => Y (t,x))) →
        let Kγ := lpNorm γ ⊤ (slabVolume T)
        ∀ {Kcurv k : ℝ}, 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ k*‖q‖^2) →
        let Bγ (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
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
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κeff*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((d^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κeff))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^a₀ →
        let cap := (eLpNorm v' ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κeff⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → d⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
        let χ := conjugatingWeight aWt R
        ∀ {m : ℕ}, bLin ≤ m →
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (bLin+4)) (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (c' (t,x)-1,v' (t,x))) →
        ∀ (Dphys : SlabEnergy T) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        ((Dphys : SpaceTime → AcousticFibre) =ᵐ[σ]
          fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) →
        ∀ (G : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2),
        (∀ i, ∀ᵐ t ∂τ, Sobolev.IsAngularWeightedTransform m 1 (physicalForceComponent Dphys i t) (G i t)) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (bLin+3)) (fun l => Γ l t)) →
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        weightedInverseBackgroundSobolevNorm (bLin+2) Bg Γ Ebg ≤ 2*Plo^a₀ →
        ∀ (Φ : ℝ → Space ≃ₜ Space), X = (fun z : SpaceTime => Φ z.1 z.2) →
        Y = (fun z : SpaceTime => (Φ z.1).symm z.2) →
        (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x))
          (v' (t,X (t,x))) (Icc 0 T) (t:ℝ)) →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^a₀ →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient aWt R z.2⟫
        let βmax := lpNorm β ⊤ (slabVolume T)
        let Cβ := lpNorm (fun z => β z • velocityJacobian v' z) ⊤ (slabVolume T)
        κeff ≤ 1-(k*T^2/Real.pi^2)*Real.exp Rγ →
        Cinv*T*βmax+Cinv^2*T^2*Cβ ≤ κeff/2 →
        let e := momentumResidual ρ v'
        (∀ t, HasSpatialWeakDerivativesTo (max m (bLin+2)) (fun l => Ebg l t)) →
        (∀ t, (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
          spatialOperatorEntries (velocityJacobian e (t,x))) →
        ∃ src : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo m src ∧
          src [] = productL2Slices (μ := τ) (ν := (volume : Measure Space)) Dphys ∧
          Real.sqrt (∑ i, ‖G i‖^2) = Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m ∧
          (∀ j ≤ m, ∃ H : Option (Fin 3) → TimeL2 T Sobolev.SpatialL2,
            (∀ i, ∀ᵐ t ∂τ, Sobolev.IsAngularWeightedTransform j 1
              (physicalForceComponent Dphys i t) (H i t)) ∧
            Real.sqrt (∑ i, ‖H i‖^2) = Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src j) ∧
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          IsWeakChaplyginPair T c' v' (fun z => (c' z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
              (H : V) (top : PhysicalInverseSpatialReadout S Yac m) (Z : List Space → Trace T EnergySpace),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ β H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ β H S.velocity Yac.source.q ∧
            SameSolutionManuscriptRecursion S Yac Plo dHigh bLin m src Bg Γ Ebg ∧
            (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
            (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
              Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
              Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                  manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                    (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨ε,C,dStep,hε,hC,hdStep,h⟩ :=
    exists_manuscriptRecursion_of_effective_curvature basis hd hD hν hSub hInv hκ₀ hd hQmax bLin a₀ hbLin
  refine ⟨ε,C,dStep,hε,hC,hdStep,?_⟩
  intro T hT κeff hEffective c v X Y O U a b c' v' ρ γ τ σ μ F V P I hc hv hCs hVs soundPath velPath mc mv cExt hcExt hExtMin CExt VExt KcExt KvExt hExtC hExtV hExtKc hExtKv C₀ Kv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs
    Kγ Kcurv k hKcurv hk hCurv hQuad Bγ K M Kd
    B hBm hMono hB hDt hDx hDens hEnv r n Rγ hn hγint ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ m hbm Bg hBg hBg₀ Dphys f Fext hDphys G hG
    hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Φ hΦ hΨ hODE
    Kflow hKflow hKflowP hKF hKG β βmax Cβ hCurvEff hDrift e hE hE₀
  obtain ⟨hcSmooth,hcRate,hcJets,hcWords,_,Lc,Ldc,hLc,hLdc⟩ := soundPath.physical_coefficients hU hCs hIU
  obtain ⟨hvSmooth,hvRate,hvJets,hvWords,hvRateWords,Lv,Ldv,hLv,hLdv⟩ := velPath.physical_coefficients hU hVs hIU
  have hSpatial (t : ℝ) (ht : t ∈ Icc 0 T) := And.intro (hcSmooth ⟨t,ht⟩) (hvSmooth ⟨t,ht⟩)
  have hFin : eLpNorm B 1 r ≠ ⊤ := by
    have hR : eLpNorm B 1 r ≤ n := le_add_of_nonneg_right (by positivity)
    exact ((hR.trans hn).trans_lt ENNReal.ofReal_lt_top).ne
  have hDecay (t : ℝ) (ht : t ∈ Ioo 0 T) : Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0) := by
    have hAt (x : Space) : U ∈ 𝓝 (t,x) := hU.mem_nhds (hIU ⟨Ioo_subset_Icc_self ht,mem_univ x⟩)
    exact momentumResidual_tendsto_zero_of_radial_envelope hMono hB hFin
      (fun x => (hCs.contDiffAt (hAt x)).differentiableAt (by norm_num))
      (fun x => (hVs.contDiffAt (hAt x)).differentiableAt (by norm_num))
      (hExtC t) (hExtV t) (fun x => (hDt t ht x).2) (hDx t ht)
  have hj := (velocityJacobian_contDiffOn_one_of_two hU hVs).continuousOn.mono hIU
  have hOS : Ioo 0 T ×ˢ (univ : Set Space) ⊆ I := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hmJ : MemLp (velocityJacobian v') ⊤ (slabVolume T) :=
    memLp_top_of_bound ((hj.mono hOS).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ))
      (KvExt:ℝ) (Eventually.of_forall fun z => hExtKv z.1 z.2)
  have hKv (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : ‖fderiv ℝ (v t) x‖ ≤ (Kv:ℝ) :=
    norm_le_slab_lpNorm_of_continuousOn hT hj hmJ (t,x) ⟨ht,mem_univ x⟩
  let Lvel := max 1 (Kv:ℝ)
  have hLvelP : Lvel ≤ Plo^a₀ := max_le (one_le_pow₀ (one_le_two.trans hPlo)) hKvCap
  have hGrad (t : Icc (0:ℝ) T) (x : Space) : ‖velocityJacobian v' (t,x)‖ ≤ Lvel :=
    (hKv t t.property x).trans (le_max_right _ _)
  obtain ⟨hGammaS,hESmooth⟩ := physical_residuals_smooth_on_closed_slices hU hIU hCs hVs
    (fun t x => hd.trans_le (hRange t t.property x).1) hcSmooth hcRate hvSmooth hvRate
  have hGammaPath := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := 1)
    (m := max (m+1) (bLin+3)) (by omega) Γ _ hGammaS hΓ hΓ₀
  have hEWords := spatialOperator_bounded_path_of_entries (n := 1) (m := max m (bLin+2))
    (by omega) _ hESmooth Ebg hE hE₀
  have hγbound := (HasContinuousBoundedSpatialDerivativesTo.norm_le_slab_lpNorm (f := γ) hT hGammaPath).2
  have hγmax (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : |γ (flowLift X (t,x))| ≤ Kγ :=
    hγbound (t,X (t,x)) ⟨ht,mem_univ _⟩
  obtain ⟨src,hOrder,hBase,hRep,hNorm⟩ := exists_manuscriptSourceJets_of_original_force m Dphys f Fext hDphys G hG
  have hMeas := (Lp.aestronglyMeasurable Dphys).congr hDphys
  obtain ⟨H,hH,hSize⟩ := hNorm m le_rfl
  have hGH : G = H := funext fun i => angular_time_force_eq (hG i) (hH i)
  refine ⟨src,hOrder,hBase,by rw [hGH]; exact hSize,hNorm,?_⟩
  exact h hT hEffective c v X Y O U hc hv hCs hVs hSpatial mc mv hcExt hExtMin hExtC hExtV hExtKc hExtKv
    (fun t ht x => (hRange t ht x).1)
    (fun t ht x => by rw [abs_of_pos (hd.trans_le (hRange t ht x).1)]; exact (hRange t ht x).2.1)
    (fun t _ x => hExtV t x) (fun t _ x => hExtKc t x) hKv hLc hLv hLdc hLdv hRange hOdd
    hO hU hIO hIU hX hXm hY hYm hMap hFlow hX₀ hInvXY hXs hYs
    lpNorm_nonneg hKcurv hk hCurv hQuad hGammaPath hγmax B hBm hMono hB hDt hDx hDens hEnv hn hγint
    hPlo haWt hAW hR hTR hTime hSmall haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap hbm Bg hBg hBg₀ src hOrder hRep hMeas
    hGammaS hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Φ hΦ hΨ hODE hvJets hvWords hcJets hcRate
    hKflow (le_max_left _ _) hKflowP hLvelP hKF hKG hGrad hCurvEff hDrift
    (hcWords 3) hESmooth hEWords hvRate (hvRateWords 1) hDecay hE hE₀

end ChaplyginBlowup.Acoustic
