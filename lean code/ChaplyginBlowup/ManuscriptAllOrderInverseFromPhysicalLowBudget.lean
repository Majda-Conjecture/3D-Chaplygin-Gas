import ChaplyginBlowup.ManuscriptAllOrderInverseFromClosedSobolevData
import ChaplyginBlowup.ManuscriptRecursionFromPhysicalLowBudget

/-! Use the paper's fixed physical budget for the same all-order inverse.
The original radius and state bounds are read on the given physical slab. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Interval RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxRecDepth 7500 in
set_option maxHeartbeats 40000000 in
/-- The common inverse and its reflected operator retain the complete finite-order recursion for the same Jacobi and acoustic solution at every cutoff. -/
theorem exists_allOrderManuscriptWeightedInverse_from_physical_low_budget_with_reflection_and_recursion
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (_hdLow : 1 ≤ dLow) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (cₚ : SpaceTime → ℝ) (vₚ : SpaceTime → Space),
        let I := Icc (0:ℝ) T ×ˢ (univ : Set Space)
        ∀ (_sound : ClosedBackgroundSobolevPath hT cₚ 1) (_vel : ClosedBackgroundSobolevPath hT vₚ 0),
        (∀ t : Icc (0:ℝ) T, Continuous (fun x => cₚ (t,x))) →
        (∀ t : Icc (0:ℝ) T, Continuous (fun x => vₚ (t,x))) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ cₚ (t,x) ∧ cₚ (t,x) ≤ D ∧ ‖vₚ (t,x)‖ ≤ ν*cₚ (t,x)) →
        (∀ t ∈ Ioo 0 T, ∀ x, vₚ (t,-x) = -vₚ (t,x)) →
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial cₚ (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ vₚ (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => cₚ (t,y)) x‖ ≤ B ‖x‖ ∧
          ‖fderiv ℝ (fun y => vₚ (t,y)) x‖ ≤ B ‖x‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        n ≤ ENNReal.ofReal ε →
        ∃ (c' : SpaceTime → ℝ) (v' : SpaceTime → Space) (Φ : ℝ → Space ≃ₜ Space),
        let X (z : SpaceTime) := Φ z.1 z.2
        let Y (z : SpaceTime) := (Φ z.1).symm z.2
        EqOn c' cₚ I ∧ EqOn v' vₚ I ∧ (∀ x, X (0,x) = x) ∧
        (∀ t x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) ∧
        (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x)) (vₚ (t,X (t,x))) (Icc 0 T) (t:ℝ)) ∧
        (∃ O : Set SpaceTime, IsOpen O ∧ I ⊆ O ∧ ContDiffOn ℝ 2 c' O ∧ ContDiffOn ℝ 2 v' O ∧
          ∀ z, 0 < c' z) ∧
        ∀ {κeff : ℝ}, κ₀ ≤ κeff →
        let a := D⁻¹
        let b := d⁻¹
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let ρₚ (z : SpaceTime) := (cₚ z)⁻¹
        let γ := relativeMassResidual ρₚ vₚ
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let C₀ : ℝ≥0 := ⟨D,hd.le.trans hD⟩
        let Kv : ℝ≥0 := ⟨lpNorm (velocityJacobian vₚ) ⊤ (slabVolume T),lpNorm_nonneg⟩
        let Kγ := lpNorm γ ⊤ (slabVolume T)
        ∀ {Kcurv k : ℝ}, 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρₚ vₚ z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρₚ vₚ z q,q⟫ ≤ k*‖q‖^2) →
        let Bγ (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian vₚ z‖+|γ z| ≤ B ‖z.2‖) →
        let Rγ := ∫ t in 0..T, Bγ t
        Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κeff*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((d^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κeff))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^dLow →
        let cap := (eLpNorm vₚ ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (cₚ (t,x)-1,vₚ (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ j, HasTimeL2SpatialWeakDerivativesTo j src) →
        (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        AEStronglyMeasurable (fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) σ →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) →
        (∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        ENNReal.ofReal (1+Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
          Sobolev.angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ Ebg‖)+
          eLpNorm (momentumResidual ρₚ vₚ) ⊤ (slabVolume T) ≤ ENNReal.ofReal (Plo^dLow) →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^dLow →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        let βₚ (z : SpaceTime) := ⟪vₚ z,conjugatingLogGradient aWt R z.2⟫
        let βmax := lpNorm βₚ ⊤ (slabVolume T)
        let Cβ := lpNorm (fun z => βₚ z • velocityJacobian vₚ z) ⊤ (slabVolume T)
        κeff ≤ 1-(k*T^2/Real.pi^2)*Real.exp Rγ →
        Cinv*T*βmax+Cinv^2*T^2*Cβ ≤ κeff/2 →
        let e := momentumResidual ρₚ vₚ
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Ebg l t)) →
        (∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
          spatialOperatorEntries (velocityJacobian e (t,x))) →
        let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient aWt R z.2⟫
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          (∀ (_hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, cₚ (t,-x) = cₚ (t,x)) q,
            soundTraceReflection T (L q) = L (soundSlabReflection T q)) ∧
          IsWeakChaplyginPair T cₚ vₚ (fun z => (cₚ z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
              (H : V) (Z : List Space → Trace T EnergySpace),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ β H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ β H S.velocity Yac.source.q ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            ∀ m, bLin ≤ m → ∃ top : PhysicalInverseSpatialReadout S Yac m,
              SameSolutionManuscriptRecursion S Yac Plo dHigh bLin m src Bg Γ Ebg ∧
              (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
                Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
                Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
                  Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                    (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                      manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                        (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨ε,C,dHigh,hε,hC,hRoot⟩ :=
    exists_allOrderManuscriptWeightedInverse_from_closed_sobolev_data_with_reflection_and_recursion basis hd hD hν hSub hInv hκ₀ hQmax bLin 1 hbLin
  obtain ⟨q,_,hLowSlab⟩ := exists_slab_low_coefficient_power_from_manuscript bLin dLow
  obtain ⟨kP,hkP,hScalar⟩ := exists_manuscript_scalar_parameter_power ⌈dLow⌉₊ q D d C Cinv κ₀ hInv hκ₀
  refine ⟨ε,C,kP*dHigh,hε,hC,?_⟩
  intro T hT cₚ vₚ I Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx r n hn
  obtain ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,hRun⟩ :=
    hRoot hT cₚ vₚ Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx hn
  refine ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,?_⟩
  intro κeff hκ a b ρ ρₚ γ τ σ μ F V P C₀ Kv Kγ Kcurv k hKu hk hCurv hQuad Bγ K M Kd hEnv Rγ hInt ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hLow Kflow hKflow hKflowP hKF hKG βₚ βmax Cβ hCurvEff hDrift e hE hE₀ β
  obtain ⟨O,hO,hIO,hCs,hVs,hPos⟩ := hQual
  have hv := ((Pv.of_eqOn hVS).physical_coefficients hO hVs hIO).1
  have hρJ : ContDiffOn ℝ 2 ρ O := hCs.inv (fun z _ => (hPos z).ne')
  have hGam := (relativeMassResidual_contDiffOn_one_of_two hO hρJ hVs
    (fun z _ => (inv_pos.mpr (hPos z)).ne')).continuousOn.mono hIO
  obtain ⟨_,_,_,hMass,_,_,_⟩ := physical_coefficients_eqOn_of_closed_background hCS hVS
  have hΓext := sobolevTrace_represents_on_closed_of_interior hT (m := bLin+3) (by omega) Γ (hΓ _) hGam
    (fun t ht => (hΓ₀ t ht).trans (EventuallyEq.of_eq (eq_spatial_slice_of_eqOn hMass ht).symm))
  have hBg' (t : Icc (0:ℝ) T) := (hBg₀ t).mono fun x hx =>
    hx.trans (congrArg₂ (fun y z => energyPairMap (y-1,z))
      (hCS (show ((t:ℝ),x) ∈ I from ⟨t.property,mem_univ _⟩)).symm
      (hVS (show ((t:ℝ),x) ∈ I from ⟨t.property,mem_univ _⟩)).symm)
  have hP₀ := zero_le_two.trans hPlo
  have hP₁ := one_le_two.trans hPlo
  have hPow : Plo^dLow ≤ Plo^⌈dLow⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP₁ (Nat.le_ceil _)
  let Q := Plo^kP
  have hPQ : Plo ≤ Q := calc
    _ = Plo^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hP₁ hkP
  let Λ := 1+Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
      Sobolev.angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ Ebg‖
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity [Sobolev.angularFourierFactor_pos]
  have heFin : eLpNorm e ⊤ (slabVolume T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_of_nonneg_left (bot_le : 0 ≤ ENNReal.ofReal Λ)).trans hLow)
  have hQuant : Λ+(eLpNorm e ⊤ (slabVolume T)).toReal ≤ Plo^dLow := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLow
    change (ENNReal.ofReal Λ+eLpNorm e ⊤ (slabVolume T)).toReal ≤ (ENNReal.ofReal (Plo^dLow)).toReal at hh
    simpa only [ENNReal.toReal_add ENNReal.ofReal_ne_top heFin,ENNReal.toReal_ofReal hΛ,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hP₀ dLow)] using hh
  obtain ⟨hKv',hKγ',hSize⟩ := hLowSlab hPlo c' (relativeMassResidual ρ v') v' Bg Γ Ebg
    (hBg _) (hΓ _)
    hBg' hΓext hv (fun t => hGam.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => show ((t:ℝ),x) ∈ I from ⟨t.property,mem_univ _⟩)) ENNReal.toReal_nonneg hQuant
  obtain ⟨_,hKvEq,hΓEq,_,_,_⟩ := physical_norms_eq_of_closed_background (a := aWt) (R := R) hT hCS hVS
  have hKv : (Kv:ℝ) ≤ Plo^q := hKvEq.symm.le.trans hKv'
  have hKγ : Kγ ≤ Plo^q := hΓEq.symm.le.trans hKγ'
  obtain ⟨hUP,hQP,hTQ,hDQ,hdQ,hκQ,hExp,hKvQ,hKdQ,hCQ,hPQ₀,hMQ,hKQ,hKγQ,hellQ⟩ :=
    hScalar hPlo hT hκ (hTime.trans hPow) hKv hKγ hInt
  have hSizeQ := hSize.trans (mul_le_mul_of_nonneg_left hQP zero_le_two)
  have hInput := hRun (κeff := κeff) (Kcurv := Kcurv) (k := k) (Plo := Q) (aWt := aWt) (R := R)
    hκ hKu hk hCurv hQuad hEnv hInt (hPlo.trans hPQ) haWt hAW hR hTR (by simpa only [pow_one] using hTQ)
    hSmall (by simpa only [inv_inv,pow_one] using hDQ) (by simpa only [pow_one] using hdQ)
    (by simpa only [pow_one] using hκQ) (by simpa only [pow_one] using hExp)
    (by simpa only [pow_one] using hKvQ) (by simpa only [pow_one] using hKdQ)
    (by simpa only [pow_one] using hCQ) (by simpa only [pow_one] using hdQ)
    (by simpa only [pow_one] using hPQ₀) (by change D ≤ Q^1; rw [pow_one]; exact hDQ)
    (by simpa only [pow_one] using hMQ) (by simpa only [pow_one] using hKQ)
    (by simpa only [pow_one] using hKγQ) (by simpa only [pow_one] using hellQ)
    Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀
    (by simpa only [pow_one] using hSizeQ) hKflow (by simpa only [pow_one] using hKflowP.trans (hPow.trans hUP))
    hKF hKG hCurvEff hDrift hE hE₀
  obtain ⟨J,F₀,Qj,Dsrc,E,L,hDsrc,hD',hL,hReflection,hWeak,Yac,H,Z,hSame,hH,hLabel,hMom,hZH,hActualRep,hInit,hBound⟩ := hInput
  refine ⟨J,F₀,Qj,Dsrc,E,L,hDsrc,hD',hL,hReflection,hWeak,Yac,H,Z,hSame,hH,hLabel,hMom,hZH,hActualRep,hInit,?_⟩
  intro m hm
  obtain ⟨top,hRec,hTop,hEst⟩ := hBound m hm
  refine ⟨top,hRec.of_parameter_power hP₀ hkP,hTop,hEst.trans (mul_le_mul_of_nonneg_right
    (manuscript_cost_of_parameter_power hP₀ (x := ((m:ℝ)+1)^5) (by positivity) hkP dHigh ((m+1)^2)) ?_)⟩
  have hBgPos : 0 ≤ manuscriptBackgroundSobolevNorm m Bg Γ Ebg := by
    unfold manuscriptBackgroundSobolevNorm
    positivity
  have hSource (s : ℕ) := mul_nonneg Sobolev.angularFourierFactor_pos.le (weightedInverseSourceSobolevNorm_nonneg src s)
  exact add_nonneg (hSource m) (mul_nonneg hBgPos (hSource bLin))

set_option maxRecDepth 7500 in
set_option maxHeartbeats 40000000 in
theorem exists_allOrderManuscriptWeightedInverse_from_physical_low_budget_with_reflection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (_hdLow : 1 ≤ dLow) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (cₚ : SpaceTime → ℝ) (vₚ : SpaceTime → Space),
        let I := Icc (0:ℝ) T ×ˢ (univ : Set Space)
        ∀ (_sound : ClosedBackgroundSobolevPath hT cₚ 1) (_vel : ClosedBackgroundSobolevPath hT vₚ 0),
        (∀ t : Icc (0:ℝ) T, Continuous (fun x => cₚ (t,x))) →
        (∀ t : Icc (0:ℝ) T, Continuous (fun x => vₚ (t,x))) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ cₚ (t,x) ∧ cₚ (t,x) ≤ D ∧ ‖vₚ (t,x)‖ ≤ ν*cₚ (t,x)) →
        (∀ t ∈ Ioo 0 T, ∀ x, vₚ (t,-x) = -vₚ (t,x)) →
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial cₚ (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ vₚ (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => cₚ (t,y)) x‖ ≤ B ‖x‖ ∧
          ‖fderiv ℝ (fun y => vₚ (t,y)) x‖ ≤ B ‖x‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        n ≤ ENNReal.ofReal ε →
        ∃ (c' : SpaceTime → ℝ) (v' : SpaceTime → Space) (Φ : ℝ → Space ≃ₜ Space),
        let X (z : SpaceTime) := Φ z.1 z.2
        let Y (z : SpaceTime) := (Φ z.1).symm z.2
        EqOn c' cₚ I ∧ EqOn v' vₚ I ∧ (∀ x, X (0,x) = x) ∧
        (∀ t x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) ∧
        (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x)) (vₚ (t,X (t,x))) (Icc 0 T) (t:ℝ)) ∧
        (∃ O : Set SpaceTime, IsOpen O ∧ I ⊆ O ∧ ContDiffOn ℝ 2 c' O ∧ ContDiffOn ℝ 2 v' O ∧
          ∀ z, 0 < c' z) ∧
        ∀ {κeff : ℝ}, κ₀ ≤ κeff →
        let a := D⁻¹
        let b := d⁻¹
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let ρₚ (z : SpaceTime) := (cₚ z)⁻¹
        let γ := relativeMassResidual ρₚ vₚ
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let C₀ : ℝ≥0 := ⟨D,hd.le.trans hD⟩
        let Kv : ℝ≥0 := ⟨lpNorm (velocityJacobian vₚ) ⊤ (slabVolume T),lpNorm_nonneg⟩
        let Kγ := lpNorm γ ⊤ (slabVolume T)
        ∀ {Kcurv k : ℝ}, 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρₚ vₚ z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρₚ vₚ z q,q⟫ ≤ k*‖q‖^2) →
        let Bγ (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian vₚ z‖+|γ z| ≤ B ‖z.2‖) →
        let Rγ := ∫ t in 0..T, Bγ t
        Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κeff*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((d^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κeff))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^dLow →
        let cap := (eLpNorm vₚ ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (cₚ (t,x)-1,vₚ (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ j, HasTimeL2SpatialWeakDerivativesTo j src) →
        (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        AEStronglyMeasurable (fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) σ →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) →
        (∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        ENNReal.ofReal (1+Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
          Sobolev.angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ Ebg‖)+
          eLpNorm (momentumResidual ρₚ vₚ) ⊤ (slabVolume T) ≤ ENNReal.ofReal (Plo^dLow) →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^dLow →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        let βₚ (z : SpaceTime) := ⟪vₚ z,conjugatingLogGradient aWt R z.2⟫
        let βmax := lpNorm βₚ ⊤ (slabVolume T)
        let Cβ := lpNorm (fun z => βₚ z • velocityJacobian vₚ z) ⊤ (slabVolume T)
        κeff ≤ 1-(k*T^2/Real.pi^2)*Real.exp Rγ →
        Cinv*T*βmax+Cinv^2*T^2*Cβ ≤ κeff/2 →
        let e := momentumResidual ρₚ vₚ
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Ebg l t)) →
        (∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
          spatialOperatorEntries (velocityJacobian e (t,x))) →
        let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient aWt R z.2⟫
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          (∀ (_hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, cₚ (t,-x) = cₚ (t,x)) q,
            soundTraceReflection T (L q) = L (soundSlabReflection T q)) ∧
          IsWeakChaplyginPair T cₚ vₚ (fun z => (cₚ z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
              (H : V) (Z : List Space → Trace T EnergySpace),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ β H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ β H S.velocity Yac.source.q ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            ∀ m, bLin ≤ m → ∃ top : PhysicalInverseSpatialReadout S Yac m,
              (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
                Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
                Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
                  Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                    (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                      manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                        (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨ε,C,dHigh,hε,hC,h⟩ := exists_allOrderManuscriptWeightedInverse_from_physical_low_budget_with_reflection_and_recursion
    basis hd hD hν hSub hInv hκ₀ hQmax bLin hbLin dLow _hdLow
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T hT cₚ vₚ I Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx r n hn
  obtain ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,hRun⟩ :=
    h hT cₚ vₚ Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx hn
  refine ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,?_⟩
  intro κeff hκ a b ρ ρₚ γ τ σ μ F V P C₀ Kv Kγ Kcurv k hKu hk hCurv hQuad Bγ K M Kd hEnv Rγ hInt ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hLow Kflow hKflow hKflowP hKF hKG βₚ βmax Cβ hCurvEff hDrift e hE hE₀ β
  obtain ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hReflection,hWeak,Yac,H,Z,hSame,hH,hLabel,hMom,hZ,hActual,hInit,hRows⟩ :=
    hRun hκ hKu hk hCurv hQuad hEnv hInt hPlo haWt hAW hR hTR hTime hSmall
      Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas
      hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hLow hKflow hKflowP hKF hKG hCurvEff hDrift hE hE₀
  refine ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hReflection,hWeak,Yac,H,Z,hSame,hH,hLabel,hMom,hZ,hActual,hInit,?_⟩
  intro m hm
  obtain ⟨top,_,hTrace,hBound⟩ := hRows m hm
  exact ⟨top,hTrace,hBound⟩

set_option maxRecDepth 7500 in
set_option maxHeartbeats 40000000 in
theorem exists_allOrderManuscriptWeightedInverse_from_physical_low_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (_hdLow : 1 ≤ dLow) :
    ∃ (ε C : ℝ) (dHigh : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (cₚ : SpaceTime → ℝ) (vₚ : SpaceTime → Space),
        let I := Icc (0:ℝ) T ×ˢ (univ : Set Space)
        ∀ (_sound : ClosedBackgroundSobolevPath hT cₚ 1) (_vel : ClosedBackgroundSobolevPath hT vₚ 0),
        (∀ t : Icc (0:ℝ) T, Continuous (fun x => cₚ (t,x))) →
        (∀ t : Icc (0:ℝ) T, Continuous (fun x => vₚ (t,x))) →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ cₚ (t,x) ∧ cₚ (t,x) ≤ D ∧ ‖vₚ (t,x)‖ ≤ ν*cₚ (t,x)) →
        (∀ t ∈ Ioo 0 T, ∀ x, vₚ (t,-x) = -vₚ (t,x)) →
        ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial cₚ (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ vₚ (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => cₚ (t,y)) x‖ ≤ B ‖x‖ ∧
          ‖fderiv ℝ (fun y => vₚ (t,y)) x‖ ≤ B ‖x‖) →
        let r := volume.restrict (Ioi (0:ℝ))
        let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
        n ≤ ENNReal.ofReal ε →
        ∃ (c' : SpaceTime → ℝ) (v' : SpaceTime → Space) (Φ : ℝ → Space ≃ₜ Space),
        let X (z : SpaceTime) := Φ z.1 z.2
        let Y (z : SpaceTime) := (Φ z.1).symm z.2
        EqOn c' cₚ I ∧ EqOn v' vₚ I ∧ (∀ x, X (0,x) = x) ∧
        (∀ t x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) ∧
        (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x)) (vₚ (t,X (t,x))) (Icc 0 T) (t:ℝ)) ∧
        (∃ O : Set SpaceTime, IsOpen O ∧ I ⊆ O ∧ ContDiffOn ℝ 2 c' O ∧ ContDiffOn ℝ 2 v' O ∧
          ∀ z, 0 < c' z) ∧
        ∀ {κeff : ℝ}, κ₀ ≤ κeff →
        let a := D⁻¹
        let b := d⁻¹
        let ρ (z : SpaceTime) := (c' z)⁻¹
        let ρₚ (z : SpaceTime) := (cₚ z)⁻¹
        let γ := relativeMassResidual ρₚ vₚ
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let μ := slabMassMeasure T ρ
        let F := SlabEnergy T
        let V := MassSlabL2 T ρ
        let P := massEstimateConstant
        let C₀ : ℝ≥0 := ⟨D,hd.le.trans hD⟩
        let Kv : ℝ≥0 := ⟨lpNorm (velocityJacobian vₚ) ⊤ (slabVolume T),lpNorm_nonneg⟩
        let Kγ := lpNorm γ ⊤ (slabVolume T)
        ∀ {Kcurv k : ℝ}, 0 ≤ Kcurv → 0 ≤ k →
        (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρₚ vₚ z‖ ≤ Kcurv) →
        (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρₚ vₚ z q,q⟫ ≤ k*‖q‖^2) →
        let Bγ (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
        let K := 2*(Kv:ℝ)
        let M := K+Kγ
        let Kd := (Kv:ℝ)+Kγ/2
        (∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian vₚ z‖+|γ z| ≤ B ‖z.2‖) →
        let Rγ := ∫ t in 0..T, Bγ t
        Rγ ≤ 2*Real.log (Real.pi*Cinv) →
        let ell := (T/Real.pi)*Real.exp (Rγ/2)
        let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κeff*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
        let S₀ := (2*C*((d^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1)
        let I₀ := S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κeff))))*
          (2*(Real.sqrt b+(Real.sqrt b*K*Real.sqrt T)*S₀))
        ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R →
        1+T+T⁻¹ ≤ Plo^dLow →
        let cap := (eLpNorm vₚ ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        let χ := conjugatingWeight aWt R
        ∀ (Bg : List Space → Trace T EnergySpace),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
        (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (cₚ (t,x)-1,vₚ (t,x))) →
        ∀ (src : List Space → TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {Fext : SpaceTime → Space},
        (∀ j, HasTimeL2SpatialWeakDerivativesTo j src) →
        (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
        AEStronglyMeasurable (fun z => energyPairMap (χ z.2*f z,χ z.2 • Fext z)) σ →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖γ (t,x)‖ ≤ B ‖x‖) →
        ∀ b₀ : ℝ, (∀ r ≥ 0, B r ≤ b₀) →
        T*(eLpNorm B 4 r).toReal^(4/3:ℝ) ≤ Qmax →
        ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
          (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) →
        (∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
        ENNReal.ofReal (1+Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
          Sobolev.angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ Ebg‖)+
          eLpNorm (momentumResidual ρₚ vₚ) ⊤ (slabVolume T) ≤ ENNReal.ofReal (Plo^dLow) →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^dLow →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
        let βₚ (z : SpaceTime) := ⟪vₚ z,conjugatingLogGradient aWt R z.2⟫
        let βmax := lpNorm βₚ ⊤ (slabVolume T)
        let Cβ := lpNorm (fun z => βₚ z • velocityJacobian vₚ z) ⊤ (slabVolume T)
        κeff ≤ 1-(k*T^2/Real.pi^2)*Real.exp Rγ →
        Cinv*T*βmax+Cinv^2*T^2*Cβ ≤ κeff/2 →
        let e := momentumResidual ρₚ vₚ
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Ebg l t)) →
        (∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
          spatialOperatorEntries (velocityJacobian e (t,x))) →
        let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient aWt R z.2⟫
        ∃ (J : (g : V) → OrdinaryJacobiSolution X v' ρ 0 g) (F₀ Q : F →L[ℝ] V)
          (Dsrc : F) (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
          let D' := Dsrc+E (L Dsrc)
          let S := J (Q D')
          let W := jointEnergyTrace hT.le (L Dsrc)
          (Dsrc : SpaceTime → AcousticFibre) =ᵐ[σ]
            (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • Fext z)) ∧
          ‖D'‖ ≤ 2*‖Dsrc‖ ∧ ‖L‖ ≤ 2*I₀ ∧
          IsWeakChaplyginPair T cₚ vₚ (fun z => (cₚ z)⁻¹^2*f z) Fext
            (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
          ∃ (Yac : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(D' z).fst)
                (ordinaryJacobiPressureForcing v' ρ 0 (F₀ D') S.velocity))
              (H : V) (Z : List Space → Trace T EnergySpace),
            (W : SpaceTime → AcousticFibre) =ᵐ[σ]
              (fun z => energyPairMap (Yac.state.p z,S.velocity z+Yac.state.q z)) ∧
            (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • Fext z+
              weightedPressureOperator aWt R c' v' z (Yac.state.p z,Yac.state.q z)) ∧
            solvesJacobiLabel X v' ρ β H 0 S.displacement ∧
            IsOrdinaryJacobiMomentum (T := T) v' ρ β H S.velocity Yac.source.q ∧
            (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
            (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
              jointEnergyTrace hT.le (Z []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) ∧
            acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0 ∧
            ∀ m, bLin ≤ m → ∃ top : PhysicalInverseSpatialReadout S Yac m,
              (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume,
                Z [] t x = top.acoustic [] t x+energyPairMap (0,top.velocity [] t x)) ∧
                Sobolev.angularFourierFactor*‖spatialSobolevTraceSize Z m‖ ≤
                  Plo^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
                    (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src m+
                      manuscriptBackgroundSobolevNorm m Bg Γ Ebg*
                        (Sobolev.angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
  obtain ⟨ε,C,dHigh,hε,hC,h⟩ := exists_allOrderManuscriptWeightedInverse_from_physical_low_budget_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin hbLin dLow _hdLow
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T hT cₚ vₚ I Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx r n hn
  obtain ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,hRun⟩ :=
    h hT cₚ vₚ Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx hn
  refine ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,?_⟩
  intro κeff hκ a b ρ ρₚ γ τ σ μ F V P C₀ Kv Kγ Kcurv k hKu hk hCurv hQuad Bγ K M Kd hEnv Rγ hInt ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hLow Kflow hKflow hKflowP hKF hKG βₚ βmax Cβ hCurvEff hDrift e hE hE₀ β
  obtain ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,_,hWeak,hRest⟩ :=
    hRun hκ hKu hk hCurv hQuad hEnv hInt hPlo haWt hAW hR hTR hTime hSmall
      Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas
      hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hLow hKflow hKflowP hKF hKG hCurvEff hDrift hE hE₀
  exact ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hWeak,hRest⟩

end ChaplyginBlowup.Acoustic
