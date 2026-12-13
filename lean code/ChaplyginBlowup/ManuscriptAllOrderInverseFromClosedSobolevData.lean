import ChaplyginBlowup.ManuscriptAllOrderInverseFromClosedTrace
import ChaplyginBlowup.ManuscriptRecursionFromClosedSobolevData

/-! Construct the extension and the particle flow of the given closed
background once, and estimate the same solution at every spatial order. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Interval RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
/-- The common inverse and its reflected operator retain the complete finite-order recursion for the same Jacobi and acoustic solution at every cutoff. -/
theorem exists_allOrderManuscriptWeightedInverse_from_closed_sobolev_data_with_reflection_and_recursion
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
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
        1+T+T⁻¹ ≤ Plo^a₀ →
        let cap := (eLpNorm vₚ ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κeff⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → d⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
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
        weightedInverseBackgroundSobolevNorm (bLin+2) Bg Γ Ebg ≤ 2*Plo^a₀ →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^a₀ →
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
  obtain ⟨ε,C,dHigh,hε,hC,h⟩ :=
    exists_allOrderManuscriptWeightedInverse_of_closed_sobolev_trace_with_reflection_and_recursion basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  let δ := annularDensityThreshold*d/4
  have hδ : 0 < δ := div_pos (mul_pos annularDensityThreshold_pos hd) (by norm_num)
  refine ⟨min ε δ,C,dHigh,lt_min hε hδ,hC,?_⟩
  intro T hT cₚ vₚ I Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx r n hn
  have hN := hn.trans (ENNReal.ofReal_le_ofReal (min_le_left ε δ))
  have hL1 : eLpNorm B 1 r ≤ n := le_add_of_nonneg_right (by positivity)
  have hRad := hL1.trans (hn.trans (ENNReal.ofReal_le_ofReal (min_le_right ε δ)))
  obtain ⟨η,c',v',Φ,hη,hIO,hCc,hCs,hCS,hCx,hMin,hDens,hCapsC,
    hVc,hVs,hVx,hCapsV,hVS,hXc,hYc,hXs,hX₀,hFlow,hXY,hODE,hFX,hFY⟩ :=
    exists_bounded_radial_sound_and_particleFlow_of_closedSobolev hT hd (fun t x => cₚ (t,x)) vₚ
      Pc.value Pc.rate Pc.accel Pv.value Pv.rate Pv.accel Pc.valueSpatial Pc.rateSpatial Pc.accelSpatial
      Pv.valueSpatial Pv.rateSpatial Pv.accelSpatial Pc.valueDeriv Pc.rateDeriv Pv.valueDeriv Pv.rateDeriv
      hcc hvc Pc.represents (fun t => by simpa only [sub_zero] using Pv.represents t)
      (fun t ht x => (hRange t ht x).1) hBm hB (fun t ht x => (hDx t ht x).1) hRad
  let X (z : SpaceTime) := Φ z.1 z.2
  let Y (z : SpaceTime) := (Φ z.1).symm z.2
  let O := Ioo (-η) (T+η) ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hCS' : EqOn c' cₚ I := hCS
  obtain ⟨MC,KC,hBC⟩ := hCapsC
  obtain ⟨MV,KV,hBV⟩ := hCapsV
  have hVS' : EqOn v' vₚ I := hVS
  have hSubI : Ioo (0:ℝ) T ×ˢ (univ : Set Space) ⊆ I := prod_mono Ioo_subset_Icc_self Subset.rfl
  obtain ⟨hDc,hDv,hJv,hMass,hEj,hJac,hEff⟩ := physical_coefficients_eqOn_of_closed_background hCS' hVS'
  have hsC (t : ℝ) (ht : t ∈ Icc 0 T) := eq_spatial_slice_of_eqOn hCS' ht
  have hsV (t : ℝ) (ht : t ∈ Icc 0 T) := eq_spatial_slice_of_eqOn hVS' ht
  have hRange' (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      d ≤ c' (t,x) ∧ c' (t,x) ≤ D ∧ ‖v' (t,x)‖ ≤ ν*c' (t,x) := by
    simpa only [hCS' (show (t,x) ∈ I from ⟨ht,mem_univ x⟩),hVS' (show (t,x) ∈ I from ⟨ht,mem_univ x⟩)] using hRange t ht x
  refine ⟨c',v',Φ,hCS',hVS',hX₀,hXY,hODE,⟨O,hO,hIO,hCs,hVs,fun z => (half_pos hd).trans_le (hMin z)⟩,?_⟩
  intro κeff hκ a b ρ ρₚ γ τ σ μ F V P C₀ Kv Kγ Kcurv k hKu hk hCurv hQuad Bγ K M Kd hEnv Rγ hInt ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Kflow hKflow hKflowP hKF hKG βₚ βmax Cβ hCurvEff hDrift e hE hE₀ β
  have hRun := h (Kcurv := Kcurv) (k := k) hT hκ (fun t x => c' (t,x)) (fun t x => v' (t,x)) X Y O O
    (fun t => (hCx t).of_le (by simp)) (fun t => (hVx t).of_le (by simp)) hCs hVs
    (Pc.of_eqOn hCS') (Pv.of_eqOn hVS') hCc.measurable hVc.measurable (half_pos hd) (fun t x => hMin (t,x))
    (fun t x => (hBC t x).1) (fun t x => (hBV t x).1) (fun t x => (hBC t x).2) (fun t x => (hBV t x).2)
    hRange' (fun t ht x => by
      have hval (y : Space) := congrFun (hsV t (Ioo_subset_Icc_self ht)) y
      exact (hval (-x)).trans ((hOdd t ht x).trans (congrArg Neg.neg (hval x)).symm))
    hO hO hIO hIO hXs hXc.measurable hYc.continuousOn hYc.measurable
    (fun z hz => ⟨hz.1,mem_univ _⟩) hFlow hX₀ (fun t _ x => hXY t x) hFX hFY
  have hcUncurry : Function.uncurry (fun t x => c' (t,x)) = c' := funext fun ⟨_,_⟩ => rfl
  have hvUncurry : Function.uncurry (fun t x => v' (t,x)) = v' := funext fun ⟨_,_⟩ => rfl
  simp only [hcUncurry,hvUncurry] at hRun
  have hJac' := hCurv.and (ae_slab_of_forall_interior fun z hz => hJac hz)
  have hQuad' := hQuad.and (ae_slab_of_forall_interior fun z hz => hEff hz)
  have hEnv' : ∀ᵐ z ∂σ, 0 < ‖z.2‖ → 2*‖velocityJacobian v' z‖+|relativeMassResidual ρ v' z| ≤ B ‖z.2‖ := by
    have hσ : σ = slabVolume T := (slabVolume_eq_prod T).symm
    rw [hσ] at hEnv ⊢
    filter_upwards [hEnv,ae_slab_of_forall_interior (P := fun z => z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space)) (fun _ hz => hz)] with z he hz
    have hm : relativeMassResidual ρ v' z = γ z := hMass hz
    simpa only [hJv hz,hm] using he
  obtain ⟨hVel,hKv,hGamma,hRγ,hβ,hβA⟩ := physical_norms_eq_of_closed_background (a := aWt) (R := R) hT hCS' hVS'
  have hLocal := hRun (Plo := Plo) (aWt := aWt) (R := R) hKu hk (hJac'.mono fun _ hz => by rw [hz.2]; exact hz.1) (hQuad'.mono fun _ hz => by rw [hz.2]; exact hz.1)
    B hBm hMono hB (fun t ht x => by
      have hz : (t,x) ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) := ⟨ht,mem_univ _⟩
      simpa only [timePartial,hDc hz,hDv hz] using hDt t ht x)
    (fun t ht x => by simpa only [hsC t (Ioo_subset_Icc_self ht),hsV t (Ioo_subset_Icc_self ht)] using hDx t ht x)
    (fun t => Eventually.of_forall (hDens t)) hEnv' hN (by simpa only [hRγ] using hInt)
  have hρPos (z : SpaceTime) : 0 < ρ z := inv_pos.mpr ((half_pos hd).trans_le (hMin z))
  have hρJ : ContDiffOn ℝ 2 ρ O := hCs.inv (fun z _ => ((half_pos hd).trans_le (hMin z)).ne')
  have hGammaCont := (relativeMassResidual_contDiffOn_one_of_two hO hρJ hVs (fun z _ => (hρPos z).ne')).continuousOn.mono hIO
  have hECont := (momentumResidualJacobian_continuousOn_of_two hO hρJ hVs (fun z _ => (hρPos z).ne')).mono hIO
  have hΓext := sobolevTrace_represents_on_closed_of_interior hT (m := bLin+3) (by omega) Γ (hΓ _) hGammaCont
    (fun t ht => (hΓ₀ t ht).trans (EventuallyEq.of_eq (eq_spatial_slice_of_eqOn hMass ht).symm))
  have hEext := sobolevTrace_represents_on_closed_of_interior hT (m := bLin+2) (by omega) Ebg (hE _)
    (spatialOperatorEntries.continuous.comp_continuousOn hECont)
    (fun t ht => (hE₀ t ht).mono fun x hx => hx.trans (congrArg spatialOperatorEntries (hEj (show ((t:ℝ),x) ∈ Ioo (0:ℝ) T ×ˢ univ from ⟨ht,mem_univ _⟩))).symm)
  have hBg' (t : Icc (0:ℝ) T) := (hBg₀ t).mono fun x hx =>
    hx.trans (congrArg₂ (fun y z => energyPairMap (y-1,z))
      (hCS' (show ((t:ℝ),x) ∈ I from ⟨t.property,mem_univ _⟩)).symm
      (hVS' (show ((t:ℝ),x) ∈ I from ⟨t.property,mem_univ _⟩)).symm)
  have hChosenODE (t : Icc (0:ℝ) T) (x : Space) :
      HasDerivWithinAt (fun s => X (s,x)) (v' (t,X (t,x))) (Icc 0 T) (t:ℝ) := by
    rw [hVS' (show ((t:ℝ),X (t,x)) ∈ I from ⟨t.property,mem_univ _⟩)]
    exact hODE t x
  obtain ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hReflection,hWeak,hRest⟩ :=
    hLocal hPlo haWt hAW hR hTR hTime
      (by simpa only [hVel,hRγ,hKv,hGamma] using hSmall)
      haInv hbCap hκInv (by simpa only [hRγ] using hExp) (by simpa only [NNReal.coe_mk,hKv] using hKvCap)
      (by simpa only [hKv,hGamma] using hKdCap) hCCap hMinCap hPCap hC₀Cap
      (by simpa only [hKv,hGamma] using hMCap) (by simpa only [hKv] using hKCap)
      (by simpa only [hGamma] using hKγCap) (by simpa only [hRγ] using hellCap)
      Bg hBg hBg' src hSrcOrder hSrc hSrcMeas
      (fun t ht x => by rw [hMass (show (t,x) ∈ Ioo (0:ℝ) T ×ˢ univ from ⟨ht,mem_univ _⟩)]; exact hGammaRad t ht x)
      b₀ hB₀ hMoment Γ Ebg hΓ hΓext hBgLo Φ rfl rfl hChosenODE
      hKflow hKflowP hKF hKG (by simpa only [hRγ] using hCurvEff)
      (by simpa only [hβ,hβA] using hDrift) hE hEext
  refine ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',?_,?_,?_,hRest⟩
  · simpa only [hRγ,hKv,hGamma] using hL
  · intro hcEven q
    apply hReflection _ q
    intro t ht x
    change c' (t,-x) = c' (t,x)
    rw [hCS' (show (t,-x) ∈ I from ⟨ht,mem_univ _⟩),
      hCS' (show (t,x) ∈ I from ⟨ht,mem_univ _⟩)]
    exact hcEven t ht x
  · apply hWeak.of_closed_background_eqOn hCS' hVS'
    exact ae_slab_of_forall_interior fun z hz => by simp only [hCS' (hSubI hz)]

set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
theorem exists_allOrderManuscriptWeightedInverse_from_closed_sobolev_data_with_reflection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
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
        1+T+T⁻¹ ≤ Plo^a₀ →
        let cap := (eLpNorm vₚ ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κeff⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → d⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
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
        weightedInverseBackgroundSobolevNorm (bLin+2) Bg Γ Ebg ≤ 2*Plo^a₀ →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^a₀ →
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
  obtain ⟨ε,C,dHigh,hε,hC,h⟩ := exists_allOrderManuscriptWeightedInverse_from_closed_sobolev_data_with_reflection_and_recursion
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T hT cₚ vₚ I Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx r n hn
  obtain ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,hRun⟩ :=
    h hT cₚ vₚ Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx hn
  refine ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,?_⟩
  intro κeff hκ a b ρ ρₚ γ τ σ μ F V P C₀ Kv Kγ Kcurv k hKu hk hCurv hQuad Bγ K M Kd hEnv Rγ hInt ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Kflow hKflow hKflowP hKF hKG βₚ βmax Cβ hCurvEff hDrift e hE hE₀ β
  obtain ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hReflection,hWeak,Yac,H,Z,hSame,hH,hLabel,hMom,hZ,hActual,hInit,hRows⟩ :=
    hRun hκ hKu hk hCurv hQuad hEnv hInt hPlo haWt hAW hR hTR hTime hSmall haInv hbCap hκInv hExp hKvCap hKdCap
      hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas
      hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo hKflow hKflowP hKF hKG hCurvEff hDrift hE hE₀
  refine ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hReflection,hWeak,Yac,H,Z,hSame,hH,hLabel,hMom,hZ,hActual,hInit,?_⟩
  intro m hm
  obtain ⟨top,_,hTrace,hBound⟩ := hRows m hm
  exact ⟨top,hTrace,hBound⟩

set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
theorem exists_allOrderManuscriptWeightedInverse_from_closed_sobolev_data
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin a₀ : ℕ) (hbLin : 5 ≤ bLin) :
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
        1+T+T⁻¹ ≤ Plo^a₀ →
        let cap := (eLpNorm vₚ ⊤ σ).toReal+max (D^3) b
        I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
        a⁻¹ ≤ Plo^a₀ → b ≤ Plo^a₀ →
        κeff⁻¹ ≤ Plo^a₀ → Real.exp Rγ ≤ Plo^a₀ → (Kv:ℝ) ≤ Plo^a₀ → Kd ≤ Plo^a₀ →
        C ≤ Plo^a₀ → d⁻¹ ≤ Plo^a₀ → P ≤ Plo^a₀ → (C₀:ℝ) ≤ Plo^a₀ →
        M ≤ Plo^a₀ → K ≤ Plo^a₀ → Kγ ≤ Plo^a₀ → ell ≤ Plo^a₀ →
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
        weightedInverseBackgroundSobolevNorm (bLin+2) Bg Γ Ebg ≤ 2*Plo^a₀ →
        ∀ {Kflow : ℝ}, 1 ≤ Kflow → Kflow ≤ Plo^a₀ →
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
  obtain ⟨ε,C,dHigh,hε,hC,h⟩ := exists_allOrderManuscriptWeightedInverse_from_closed_sobolev_data_with_reflection
    basis hd hD hν hSub hInv hκ₀ hQmax bLin a₀ hbLin
  refine ⟨ε,C,dHigh,hε,hC,?_⟩
  intro T hT cₚ vₚ I Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx r n hn
  obtain ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,hRun⟩ :=
    h hT cₚ vₚ Pc Pv hcc hvc hRange hOdd B hBm hMono hB hDt hDx hn
  refine ⟨c',v',Φ,hCS,hVS,hX₀,hXY,hODE,hQual,?_⟩
  intro κeff hκ a b ρ ρₚ γ τ σ μ F V P C₀ Kv Kγ Kcurv k hKu hk hCurv hQuad Bγ K M Kd hEnv Rγ hInt ell J₀ S₀ I₀
    Plo aWt R hPlo haWt hAW hR hTR hTime cap hSmall haInv hbCap hκInv hExp hKvCap hKdCap
    hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap χ Bg hBg hBg₀ src f Fext hSrcOrder hSrc hSrcMeas
    hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo Kflow hKflow hKflowP hKF hKG βₚ βmax Cβ hCurvEff hDrift e hE hE₀ β
  obtain ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,_,hWeak,hRest⟩ :=
    hRun hκ hKu hk hCurv hQuad hEnv hInt hPlo haWt hAW hR hTR hTime hSmall haInv hbCap hκInv hExp hKvCap hKdCap
      hCCap hMinCap hPCap hC₀Cap hMCap hKCap hKγCap hellCap Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas
      hGammaRad b₀ hB₀ hMoment Γ Ebg hΓ hΓ₀ hBgLo hKflow hKflowP hKF hKG hCurvEff hDrift hE hE₀
  exact ⟨J,F₀,Q,Dsrc,E,L,hDsrc,hD',hL,hWeak,hRest⟩

end ChaplyginBlowup.Acoustic
