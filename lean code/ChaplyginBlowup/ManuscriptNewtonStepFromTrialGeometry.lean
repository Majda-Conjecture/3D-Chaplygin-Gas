import ChaplyginBlowup.ManuscriptWeakInverseForNewton
import ChaplyginBlowup.ClosedSoundNewtonLowTimeBudget
import ChaplyginBlowup.ManuscriptNewtonTrialBackgroundBudget
import ChaplyginBlowup.ManuscriptNewtonInverseBudgetMonotonicity
import ChaplyginBlowup.WeightedBackgroundDerivativeFactor
import ChaplyginBlowup.ScaledSoundScheduledStepFromInverse

/-! Apply the actual Chapter 3 inverse and the first Newton radius
estimate when the original low physical conditions hold at the trial. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton Variational Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 58000000 in
/-- The physical scheduled-step estimate on a single trial field. Both the
uniform low-constant family and its fixed-order specialization use this type. -/
abbrev ManuscriptNewtonScheduledStepEstimate
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (bLin b : ℕ) (hbLin : 5 ≤ bLin) (hb : bLin+2 ≤ b)
    (dLow Bbase Bphys ε C Kstep : ℝ) : Prop :=
  ∀ {T : ℝ} (hT : 0 < T) (cₚ : SpaceTime → ℝ) (vₚ : SpaceTime → Space),
    let _I := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ∀ (_sound : ClosedBackgroundSobolevPath hT cₚ 1) (_vel : ClosedBackgroundSobolevPath hT vₚ 0),
    (∀ t : Icc (0:ℝ) T, Continuous (fun x => cₚ (t,x))) →
    ContDiff ℝ 2 vₚ →
    (∀ t : Icc (0:ℝ) T, Continuous (fun x => vₚ (t,x))) →
    (∀ t ∈ Icc 0 T, ∀ x, d ≤ cₚ (t,x) ∧ cₚ (t,x) ≤ D ∧ ‖vₚ (t,x)‖ ≤ ν*cₚ (t,x)) →
    (∀ t ∈ Icc 0 T, ∀ x, vₚ (t,-x) = -vₚ (t,x)) →
    (∀ t ∈ Icc 0 T, ∀ x, cₚ (t,-x) = cₚ (t,x)) →
    ContDiff ℝ 2 cₚ →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => cₚ (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => vₚ (t,x))) →
    ∀ B : ℝ → ℝ, Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
    (∀ t ∈ Ioo 0 T, ∀ x, |timePartial cₚ (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ vₚ (t,x) (1,0)‖ ≤ B ‖x‖) →
    (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => cₚ (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => vₚ (t,y)) x‖ ≤ B ‖x‖) →
    let r := volume.restrict (Ioi (0:ℝ))
    let n := eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r
    n ≤ ENNReal.ofReal ε →
    ∀ Xref Yref : SpaceTime → Space,
    (∀ x, Xref (0,x) = x) →
    (∀ (t : Icc (0:ℝ) T) x,
      HasDerivWithinAt (fun s => Xref (s,x)) (vₚ (t,Xref (t,x))) (Icc 0 T) (t:ℝ)) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ x, Xref (t,Yref (t,x)) = x) →
    ∀ {G freq : ℝ}, (hf : 1 ≤ freq) → 1 ≤ G → Real.log freq ≤ G →
    ∀ {κeff : ℝ}, κ₀ ≤ κeff →
    let a := D⁻¹
    let bInv := d⁻¹
    let ρₚ (z : SpaceTime) := (cₚ z)⁻¹
    let γ := relativeMassResidual ρₚ vₚ
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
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
      (2*(Real.sqrt bInv+(Real.sqrt bInv*K*Real.sqrt T)*S₀))
    ∀ {Plo aWt R : ℝ}, 2 ≤ Plo → Real.log Plo ≤ Bphys*G →
    (haWt : 0 ≤ aWt) → aWt ≤ (3:ℝ)/2 → (hR : 1 ≤ R) → T ≤ R →
    1+D+d⁻¹+(1-ν)⁻¹ ≤ Plo^dLow →
    1+T+T⁻¹ ≤ Plo^dLow →
    let cap := (eLpNorm vₚ ⊤ σ).toReal+max (D^3) bInv
    I₀*((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2 →
    let χ := conjugatingWeight aWt R
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (cₚ (t,x)-1,vₚ (t,x))) →
    ∀ (S S₁ : List Space → Trace T EnergySpace) (f : SpaceTime → ℝ) (Fext : SpaceTime → Space),
    (∀ j t, HasSpatialWeakDerivativesTo j (fun w => S w t)) →
    (∀ j t, HasSpatialWeakDerivativesTo j (fun w => S₁ w t)) →
    (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w))
      (S₁ w t) (Icc 0 T) t) →
    let src (w : List Space) := traceToLp hT.le (S w)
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
    (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Xref (t,x))) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal Kflow) →
    (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Yref (t,x))) ⊤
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
    Continuous f → Continuous Fext →
    (∀ (t : Icc (0:ℝ) T) x, (Fext (t,x),f (t,x)) = -soundResidual vₚ cₚ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => Fext (t,x))) →
    (∀ t, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) →
    (∀ᵐ t ∂τ, (fun x => energyPairMap (χ x*f (t,x),χ x • Fext (t,x))) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    ∀ (Z V : Fin 3 → List Space → Trace T EnergySpace)
      (hZ : ∀ i j t, HasSpatialWeakDerivativesTo j (fun l => Z i l t))
      (hZt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (Z i.castSucc w)) (Z i.succ w t) (Icc 0 T) t),
    (∀ i j t, HasSpatialWeakDerivativesTo j (fun l => V i l t)) →
    (∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (V i.castSucc w)) (V i.succ w t) (Icc 0 T) t) →
    (∀ t, (V 0 [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation vₚ cₚ (t,x)) →
    (∀ t, (V 1 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => directional (1,0) (soundPerturbation vₚ cₚ) (t,x)) →
    (∀ i j, ‖spatialSobolevTraceSize (V i) j‖ ≤
      (2:ℝ)^(2*j)*(2:ℝ)^(4*(j+1)^3)*‖spatialSobolevTraceSize (Z i) j‖) →
    Bg = V 0 →
    let p := zero_lt_one.trans_le hf
    let E := ScaledSoundCorrectionSpace hT.le p b
    let Ftr := Trace T EnergySpace
    let Pm (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] E :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
    let Qm (m : ℕ) : ScaledSoundSourceSpace hT.le p (b+m) →L[ℝ] Ftr :=
      scaledSoundSourceNewtonReadout hT.le p (b+m)
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    let Arest := weightedSoundRestLinear hT.le p b aWt (zero_lt_one.trans_le hR)
    let BB₀ := weightedSoundBilinear hT.le p haWt (zero_lt_one.trans_le hR) b (by omega)
    let AL : E →L[ℝ] Ftr := angularFourierFactor • Arest
    let BB : E →L[ℝ] E →L[ℝ] Ftr := angularFourierFactor • BB₀
    let J := scaledSoundCorrectionConstraint hT.le p b
    ∀ (iter : ℕ) (base z : E),
    let u := base+z
    let r := iterationRadius 1 iter
    let δ := radiusLoss iter
    let N := AL u+BB u u
    let L (w : E) : Ftr := AL w+BB u w+BB w u
    carlemanOrderNorm G freq Pm base ≤ ENNReal.ofReal (Real.exp (Bbase*G)) →
    carlemanOrderNorm (r*G) freq Pm z ≤ 1 →
    ‖u‖ ≤ Real.exp (Bbase*G)+1 →
    S [] = -(Arest u+BB₀ u u) → Z 0 [] = W u →
    (∀ t, (W u t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • soundPerturbation vₚ cₚ (t,x)) →
    ∃ w : E, L w = -N ∧ J w = 0 ∧
      carlemanOrderNorm ((r+δ)*G) freq Pm w ≤ ENNReal.ofReal (Real.exp (Kstep*G*δ⁻¹^15))*
        carlemanOrderNorm (r*G) freq Qm N

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 58000000 in
/-- The radial allowance and low inverse constant depend only on the fixed
low data. The retained orders and high Newton budgets are chosen afterward. -/
theorem exists_manuscriptNewtonScheduledStep_of_trial_geometry_uniformLowConstants
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (hdLow : 1 ≤ dLow) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (b : ℕ) (hb : bLin+2 ≤ b) {Bbase Bphys : ℝ}, 0 ≤ Bbase →
      ∃ Kstep B : ℝ, 0 < Kstep ∧ Bbase ≤ B ∧
      ManuscriptNewtonScheduledStepEstimate (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        hd hD bLin b hbLin hb dLow Bbase Bphys ε C Kstep := by
  obtain ⟨ε,C,dHigh,hε,hC,hWeak⟩ :=
    exists_manuscriptWeakInverseForNewton basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  refine Exists.intro ε (Exists.intro C ⟨hε,hC,?_⟩)
  intro b hb Bbase Bphys hBbase
  let qTime := exists_closedSoundNewtonLowTimeBudget hBbase bLin b hb
  let Ct := qTime.choose
  have hTimeData := qTime.choose_spec
  rcases hTimeData with ⟨_,hTimeLow⟩
  let B := max Bbase (max (dLow*Bphys) Ct)
  have hBase : Bbase ≤ B := le_max_left _ _
  have hB : 0 ≤ B := hBbase.trans hBase
  let a₀ := 2*(bLin+3)+1+⌈dLow⌉₊
  let dBg := 8+2*a₀
  have hb₃ : 3 ≤ bLin := by omega
  let qBg := exists_manuscriptNewtonTrialBackgroundBudget bLin hb₃ dLow
  let Cbg := qBg.choose
  have hBgData := qBg.choose_spec
  rcases hBgData with ⟨hCbg,hBgBudget⟩
  let qStep := exists_scaledSoundScheduledStep_of_manuscriptWeakInverse
    hCbg.le hB dHigh a₀ bLin b dBg hb₃ hb
  let K := qStep.choose
  have hStepData := qStep.choose_spec
  rcases hStepData with ⟨hK,hStep⟩
  refine ⟨K,B,hK,hBase,?_⟩
  unfold ManuscriptNewtonScheduledStepEstimate
  intro T hT cₚ vₚ I Pc Pv hcc hvJoint hvc hRange hOdd hEven hcJoint hcS hvS Bw hBm hMono hB₀ hDt hDx
    rμ n hn Xref Yref hRefStart hRefODE hRefXY G freq hf hG hLog
    κeff hκ a b' ρₚ γ τ σ Pconst C₀ Kv Kγ Kcurv k hKu hk hCurv hQuad Bγ Kj M Kd hEnv Rγ hInt ell J₀ S₀ I₀
    Plo aWt R hPlo hPloLog haWt hAW hR hTR hSoundCap hTime cap hSmall χ Bg hBg hBg₀
    S S₁ f Fext hS hS₁ hSt src hSrcOrder hSrc hSrcMeas hGammaRad b₀ hBcap hMoment
    Γ Ebg hΓ hΓ₀ hLow Kflow hKflow hKflowP hXF hYF βₚ βmax Cβ hCurvEff hDrift e hE hE₀
    hfc hFC hForce hFS hSourceRep hSourceAE Z V hZ hZt hV hVt hV₀ hV₁ hLoss hBgSame
    p E Ftr Pm Qm W Arest BB₀ AL BB J iter base z u radius δ N L hGauge hz huNorm hNeg hZBase hTrial
  have hGeom := hWeak hT cₚ vₚ Pc Pv hcc hvJoint hvc hRange
    (fun t ht => hOdd t (Ioo_subset_Icc_self ht)) Bw hBm hMono hB₀ hDt hDx hn Xref Yref hRefStart hRefODE hRefXY
  let c' := hGeom.choose
  have hGeomData := hGeom.choose_spec
  rcases hGeomData with ⟨hExt,hRun⟩
  have hAbs : |aWt| ≤ (3:ℝ)/2 := (abs_of_nonneg haWt).trans_le hAW
  have hInverse := hRun hκ hKu hk hCurv hQuad hEnv hInt hPlo haWt hAbs hR hTR hTime hSmall
    Bg hBg hBg₀ src hSrcOrder hSrc hSrcMeas hGammaRad b₀ hBcap hMoment Γ Ebg hΓ hΓ₀ hLow hKflow
    hKflowP hXF hYF hCurvEff hDrift hE hE₀
  let Dsrc := hInverse.choose
  let Lin := hInverse.choose_spec.choose
  let U := hInverse.choose_spec.choose_spec.choose
  have hInvData := hInverse.choose_spec.choose_spec.choose_spec
  have hLowV : ENNReal.ofReal (1+angularFourierFactor*‖spatialSobolevTraceSize (V 0) (bLin+6)‖+
      angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ Ebg‖)+
      eLpNorm e ⊤ (slabVolume T) ≤ ENNReal.ofReal (Plo^dLow) := by simpa only [hBgSame] using hLow
  have hTimeBudget := hTimeLow hT hf hG hLog u huNorm Z hZ hZt hZBase V hLoss
  let A := Real.exp (Ct*G)
  let Ptemp := Plo^dLow
  have hPloTemp : Plo ≤ Ptemp := calc
    Plo = Plo^(1:ℝ) := (Real.rpow_one Plo).symm
    _ ≤ Ptemp := Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hPlo) hdLow
  have hPt : 2 ≤ Ptemp := hPlo.trans hPloTemp
  have hPtPow : Ptemp ≤ Ptemp^dLow := calc
    Ptemp = Ptemp^(1:ℝ) := (Real.rpow_one Ptemp).symm
    _ ≤ Ptemp^dLow := Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hPt) hdLow
  have hPtLog : Real.log Ptemp ≤ (dLow*Bphys)*G := by
    rw [show Ptemp = Plo^dLow from rfl,Real.log_rpow (zero_lt_two.trans_le hPlo),mul_assoc]
    exact mul_le_mul_of_nonneg_left hPloLog (zero_le_one.trans hdLow)
  have hDp : D ≤ Ptemp := by
    linarith only [hSoundCap,inv_nonneg.mpr hd.le,inv_nonneg.mpr (sub_nonneg.mpr hSub.le)]
  have hdp : d⁻¹ ≤ Ptemp := by
    linarith only [hSoundCap,hd.le.trans hD,inv_nonneg.mpr (sub_nonneg.mpr hSub.le)]
  have hCTemp (t : Icc (0:ℝ) T) x : cₚ (t,x) ∈ Icc Ptemp⁻¹ Ptemp := by
    have h := hRange t t.property x
    have hInv := (inv_le_inv₀ (zero_lt_two.trans_le hPt) (inv_pos.mpr hd)).mpr hdp
    rw [inv_inv] at hInv
    exact ⟨hInv.trans h.1,h.2.1.trans hDp⟩
  have hEForce (t : Icc (0:ℝ) T) x : Fext (t,x) = -(soundResidual vₚ cₚ (t,x)).1 :=
    congrArg Prod.fst (hForce t x)
  have hBud := hBgBudget hT hPt hG hPtLog (show A ≤ Real.exp (Ct*G) from le_rfl) (hTime.trans hPtPow)
    cₚ vₚ Fext hcJoint hvJoint hcS hvS hFS hEForce hCTemp (V 0) (V 1) Γ Ebg
    (hV 0) (hV 1) hΓ hE hV₀ hV₁ (hVt 0) hΓ₀ hE₀ (hLowV.trans (ENNReal.ofReal_le_ofReal hPtPow))
    hTimeBudget.1 hTimeBudget.2
  obtain ⟨Pnew,hPnew,hLogP,hAP,hTP,hFixed,hHigh⟩ := hBud
  have hPloNew : Plo ≤ Pnew := hPloTemp.trans hPnew
  have hLogP' : Real.log Pnew ≤ B*G :=
    hLogP.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hG))
  have hJac : ∀ᵐ w ∂slabVolume T, ‖velocityJacobian vₚ w‖ ≤ b₀ :=
    ae_slab_of_forall_interior fun y hy => (hDx y.1 hy.1 y.2).2.trans (hBcap ‖y.2‖ (norm_nonneg _))
  let V₀ := ν*D
  have hRange' (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      d ≤ cₚ (t,x) ∧ cₚ (t,x) ≤ D ∧ ‖vₚ (t,x)‖ ≤ V₀ := by
    have h := hRange t (Ioo_subset_Icc_self ht) x
    exact ⟨h.1,h.2.1,h.2.2.trans (mul_le_mul_of_nonneg_left h.2.1 hν)⟩
  have hTop (m : ℕ) (hm : bLin ≤ m) : angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤
      Pnew^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
        (angularFourierFactor*weightedInverseSourceSobolevNorm src m+
          manuscriptBackgroundSobolevNorm m (V 0) Γ Ebg*(angularFourierFactor*weightedInverseSourceSobolevNorm src bLin)) := by
    have h := manuscriptInverseSpatialBound_mono_parameter (zero_le_two.trans hPlo) hPloNew dHigh bLin m
      U Bg src Γ Ebg (hInvData.2.2.2.2.2.2 m hm)
    simpa only [hBgSame] using h
  have hWeight (j : ℕ) (_hj : b ≤ j) :
      1+‖spatialSobolevTraceSize (V 0) (j+2)‖+‖spatialSobolevTraceSize (V 1) (j+1)‖ ≤
        (2:ℝ)^(2*(j+2)+4*(j+3)^3)*
          (1+‖spatialSobolevTraceSize (Z 0) (j+2)‖+‖spatialSobolevTraceSize (Z 1) (j+1)‖) :=
    backgroundDerivativeFactor_le_of_timeLayerNorms (V 0) (V 1) (Z 0) (Z 1) j (hLoss 0 (j+2)) (hLoss 1 (j+1))
  have hGauge' := hGauge.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hBase (zero_le_one.trans hG))))
  exact hStep hT haWt hR hAW hf (hPlo.trans hPloNew) (Real.exp_pos _) hG hLog hLogP' hAP hTP
    cₚ c' f vₚ Fext Lin Dsrc hExt hEven hOdd (hInvData.2.1 hEven) hForce hfc hFC hcS hvS hcJoint hvJoint Pc Pv
    d D V₀ b₀ hd hRange' hJac hInvData.2.2.1 U S S₁ (V 0) (V 1) hInvData.2.2.2.1 hS hS₁ hSt
    (hV 0) (hV 1) hV₀ hV₁ hInvData.2.2.2.2.2.1 hInvData.1 hInvData.2.2.2.2.1 hSrcMeas
    hSourceAE hSourceRep Γ Ebg hFixed hTimeBudget.1 hTimeBudget.2 hSrcOrder hTop
    (fun j hj => hHigh j (by omega)) Z hZ hZt hWeight iter base z hGauge' hz hNeg hZBase hTrial

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 58000000 in
theorem exists_manuscriptNewtonScheduledStep_of_trial_geometry
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin b : ℕ) (hbLin : 5 ≤ bLin) (hb : bLin+2 ≤ b) (dLow : ℝ) (hdLow : 1 ≤ dLow)
    {Bbase Bphys : ℝ} (hBbase : 0 ≤ Bbase) :
    ∃ ε C Kstep B : ℝ, 0 < ε ∧ 0 < C ∧ 0 < Kstep ∧ Bbase ≤ B ∧
      ManuscriptNewtonScheduledStepEstimate (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        hd hD bLin b hbLin hb dLow Bbase Bphys ε C Kstep := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptNewtonScheduledStep_of_trial_geometry_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  obtain ⟨Kstep,B,hK,hBase,step⟩ := pick b hb (Bphys := Bphys) hBbase
  exact ⟨ε,C,Kstep,B,hε,hC,hK,hBase,step⟩

end ChaplyginBlowup.Acoustic
