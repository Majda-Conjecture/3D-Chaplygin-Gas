import ChaplyginBlowup.SecondPacketExactOnSelectedChild
import ChaplyginBlowup.SecondPacketComparisonsOnCorrectedPrefix

/-! The selected first child and the one prescribed second correction
supply both comparisons on their original closed time intervals. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight TimeSobolev Helmholtz EulerPacketMovingFrame

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 65000000 in
theorem exists_second_packet_comparisons_on_selected_child
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax η : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (hη : 0 < η) (hη₈ : η < 1/8) (hκη : κ₀ ≤ η)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    (Cflow Cnext CH δbudget : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) (hδbudget : 0 < δbudget) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    let εprefix := secondPacketPrefixRadialTolerance basis bLin hLin
    let εsolver := secondPacketNewtonRadialTolerance basis hi hk₀ hQmax bLin bStar hLin
    ∃ Csolver : ℝ, 0 < Csolver ∧
    ∀ q : ℕ, 1 ≤ q →
    let b := max (q+6) (max (bStar+6) (bLin+10))
    let hb : bLin+10 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∃ (Cq Dq CflowNew : ℝ) (Nmin : ℕ), 0 < Cq ∧ 1 ≤ CflowNew ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    ∀ {N : ℕ}, Nmin ≤ N → ∀ (degree : ℕ), 101 ≤ degree → ∀ {Cmajor Er ε : ℝ},
      1 ≤ Cmajor → 0 ≤ Er → 0 < ε → ε ≤ εsolver → ε^(4/3:ℝ) ≤ Qmax →
    ∃ Ecap Rexp : ℝ, 0 < Ecap ∧ 1 ≤ Rexp ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ absPhys timeBudget δ Rw Tbudget : ℝ}
      {child : ExactOuterLayer μ z 1} {old₀ : ExactOuterLayer μ z 0} {Φ : ℝ → Space ≃ₜ Space}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst K (Function.uncurry old₀.flow.v)} {hμ : 0 < μ}
      {freqFirst RmeanFirst U Pparent P₀ Yquarter εfirst X Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst DqFirst : ℝ}
      {qFirst b₀ bFirst Nfirst : ℕ} {hFreq : 1 ≤ freqFirst} {hRold : 1 ≤ Rold} {hbFirst : 6 ≤ bFirst},
      (cert : IsFirstPacketExactOuterChild ray hμ hFreq hRold qFirst b₀ bFirst hbFirst Nfirst RmeanFirst U Pparent P₀
        Yquarter εfirst X Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst DqFirst child) →
      0 ≤ Tbudget → μ*Tbudget ≤ 1 → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
      ray.data.targetTime = outerSlowWidth z 0 → Sslow ≤ 1 → Sslow ≤ seedTime →
      Bflow ≤ Cflow*(1+z^2) → Rold ≤ Real.exp (Er*z^2) → Rw ≤ Real.exp (Er*z^2) →
      (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext) →
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
      ExactPhysicalPacketCurvature (Sslow/μ) absPhys timeBudget child.flow →
      timeBudget ≤ min (1/2) (1-4*η) → 0 ≤ absPhys → budget ≤ 1 →
      0 ≤ δ → δ ≤ annularDensityThreshold*(1/2)/4 → 21*δ ≤ min (min εprefix 1) ε → 1 ≤ Rw →
      SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal δ) child.flow →
      SecondPacketActualGeometryWithHistory child Φ Cnext CH →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let s : I := ⟨child.target,window.1.le,window.2.1.le.trans window.2.2.2.2.1.le⟩
      let ℓ := Real.exp (-8*z^2)
      let τ := μ*child.target
      let Y₀ (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (τ,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y₀ w)
      ∃ (hτ : 0 < τ) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u ∧
      (∀ t ∈ Icc 0 τ, ‖u 0 t‖ ≤ (secondPacketHistoryLabelCap μ z Cnext CH)^34) ∧
      ∃ (D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)) (F F₁ Z Z₁ : ℝ → ℝ),
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ ∧
      D.s₀⁻¹ ≤ 2*secondPacketHistoryLabelCap μ z Cnext CH ∧
      (∀ label t, t ∈ Icc 0 D.t₀ → ‖D.r label t‖*‖D.w label t‖ ≤ Real.exp (-(z^4)/32)*D.targetSize) ∧
      (∀ label t, t ∈ Icc 0 1 → D.size label t ≤ Real.exp (-(z^4)/32)*D.targetSize) ∧
      (∀ label t, t ∈ Icc 0 (D.time D.H) → ‖D.r label t‖*‖D.w label t‖ ≤ (64*Real.exp 6+1)*D.targetSize) ∧
      0 < D.amplitude ∧ Real.log D.amplitude ≤ -(z^4)/32 ∧
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y₀ w)) •
        u (Y₀ w) (μ*w.1)
      let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      ∃ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
          (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v))
        (Ψ : ℝ → Space ≃ₜ Space) (g : Trace T ℝ) (Rmean Ucost Ugrad : ℝ),
        EqOn Ψ Φ I ∧ Rw ≤ Rmean ∧ Rmean ≤ max Rw (Real.exp (45*Ecap*z^2)) ∧
        1 ≤ Ugrad ∧ Ugrad ≤ Ucost ∧ Ucost ≤ Ecap*z^2 ∧
        Peak ≤ Real.exp Ucost ∧
        (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t)) ∧
          0 < g t ∧ D.amplitude*g t ≤ Peak ∧ (t ≤ s → g t = 1)) ∧
        let X (w : SpaceTime) := Ψ w.1 w.2
        let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
        let amp (t : I) := D.amplitude*g t
        let Ω := S ×ˢ (univ : Set ℝ)
        ∃ P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp leading,
          (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ Ω,
            P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
              soundStateReflect (P.mean i w.1+P.oscillation i w)) ∧
          (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
            (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
              (coeff.C (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) ∧
          P.CommonCostBound Ucost Ugrad ∧
          let freq := outerLayerFrequency z 1
          let Ugraph (w : SpaceTime) := old w+
            ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph freq φ w))
          ∃ (hf : 1 ≤ freq) (Rcorr : ℝ) (hRadius : 1 ≤ Rcorr),
            Rold ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ Real.exp (Rexp*z^2) ∧
            let r := (ℓ/2)*closedFlowJacobianSup T Φ
            let Cfast := 2*(64*Real.exp 6+1)
            let Jcorr := 6*freq^(-(N:ℝ)+Dq)
            let cOld (w : SpaceTime) := (child.flow.ρ w.1 w.2)⁻¹
            let vOld := Function.uncurry child.flow.v
            ∃ A M : ℝ,
              PreparedPacketCompleteChildOnGraphWithComparisons (d := 1/2) (D := 2) (ν := 1/2) (Cinv := Cinv)
                (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
                (1+Real.log freq) dLow Bphys γ Cq Dq CflowNew hT hf (by norm_num : 1 < (5:ℝ)/4)
                hRadius q bLin b N hLin hb Ugraph child.target Tbudget Rmean r A M cOld coeff.C vOld coeff.V ∧
              (∀ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space),
                PreparedPacketSpatialRadialDifference T Tbudget (5/4) Rmean Rcorr r A M Jcorr coeff.C cNew coeff.V vNew →
                let Benv (x : ℝ) := A*(Iio (2*r)).indicator (fun _ => (1:ℝ)) x+
                  M*radialPowerEnvelope (5/4) Rmean x+Jcorr*radialPowerEnvelope (5/4) Rcorr x
                let νr := (volume : Measure ℝ).restrict (Ioi 0)
                (∫ x in Ioi (0:ℝ), Benv x) ≤ outerLayerRadialCost (5*(Cfast+3)) z 1 ∧
                eLpNorm Benv 1 νr+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm Benv 4 νr ≤ ENNReal.ofReal (δbudget*μ^2) ∧
                ∀ (t : I) x,
                  ‖fderiv ℝ (fun y => cNew (t,y)-cOld (t,y)) x‖+
                    ‖fderiv ℝ (fun y => vNew (t,y)-vOld (t,y)) x‖ ≤ Benv ‖x‖) := by
  intro d₀ k₀ dLow εprefix εsolver
  obtain ⟨Csolver,hCsolver,pick⟩ :=
    exists_second_packet_exact_correction_on_selected_child basis hi hk₀ hQmax hη hη₈ hκη
      bLin bStar hLin Cflow Cnext CH hFlow hNext
  refine ⟨Csolver,hCsolver,?_⟩
  intro q hq b hb
  obtain ⟨Bphys,γ,hBphys,hγ,Cq,Dq,CflowNew,Nmin,hCq,hFlowNew,hDq,hNmin,choose⟩ := pick q
  refine ⟨Bphys,γ,hBphys,hγ,Cq,Dq,CflowNew,Nmin,hCq,hFlowNew,hDq,hNmin,?_⟩
  intro N hN degree hDegree Cmajor Er ε hMajor hEr hε hSmall hQ
  have hSix : 6 ≤ N := (le_max_left _ _).trans (hNmin.trans hN)
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ 6).trans hSix
  have hOrder : ⌈Dq⌉₊+q+20 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hNmin.trans hN))
  have hCut : Dq+4 ≤ (N:ℝ) := by
    have ho : ((⌈Dq⌉₊:ℕ):ℝ)+(q:ℝ)+20 ≤ N := by exact_mod_cast hOrder
    linarith only [ho,Nat.le_ceil Dq,Nat.cast_nonneg (α := ℝ) q]
  obtain ⟨Ecap,Rexp,hEcap,hRexp,selected⟩ := choose hN degree hDegree hMajor hEr hε hSmall hQ
  refine ⟨Ecap,Rexp,hEcap,hRexp,?_⟩
  filter_upwards [selected,
    eventually_second_packet_comparisons_on_corrected_prefix q N hq hN₁ Cflow Cnext CH Ecap Rexp δbudget
      hFlow hNext hEcap.le hδbudget]
    with z build compare
  intro μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ absPhys timeBudget δ Rw Tbudget
    child old₀ Φ ray hμ freqFirst RmeanFirst U Pparent P₀ Yquarter εfirst X Ch εsolverFirst CsolverFirst
    BphysFirst γFirst CqFirst DqFirst qFirst b₀ bFirst Nfirst hFreq hRold hbFirst cert
    hTbudget hClock hμ₁ mach target slow clock flowCost oldRadius rwRadius window center grad physical
    timeCap absPos budgetSmall δ₀ δCap δSmall hRw radial history T hT I S s ℓ τ Y₀ m₀ normal φ
  obtain ⟨hτ,hn,ξ,u,hu,past,D,F,F₁,Zg,Z₁,geom,scale,oldSize,earlySize,peakSize,positive,decay,
    coeff,Ψ,g,Rmean,Ucost,Ugrad,same,hRwmean,meanMax,hUA,hAU,hBudget,peakPrice,readAmp,P,reflect,second,common,
    hf,Rcorr,hRadius,hOldCorr,hMeanCorr,hTCorr,rCorr,solution⟩ :=
    build cert hμ₁ mach target slow clock flowCost oldRadius rwRadius window center grad physical timeCap
      absPos budgetSmall δ₀ δCap δSmall hRw radial history
  refine ⟨hτ,hn,ξ,u,hu,past,D,F,F₁,Zg,Z₁,geom,scale,oldSize,earlySize,peakSize,positive,decay,
    coeff,Ψ,g,Rmean,Ucost,Ugrad,same,hRwmean,meanMax,hUA,hAU,hBudget,peakPrice,readAmp,P,reflect,second,common,
    hf,Rcorr,hRadius,hOldCorr,hMeanCorr,hTCorr,rCorr,?_⟩
  have amplitude (t : I) : 0 < D.amplitude*g t ∧ D.amplitude*g t ≤ 8*Real.exp 6*D.δ*D.hchild/D.s₀ :=
    ⟨mul_pos positive (readAmp t).2.1,(readAmp t).2.2.1⟩
  have pastAmplitude (t : I) (ht : (t:ℝ) ≤ child.target) : D.amplitude*g t = D.amplitude := by
    rw [(readAmp t).2.2.2 ht,mul_one]
  exact compare cert hTbudget hClock hμ₁ mach slow (hRw.trans hRwmean) (hMeanCorr.trans rCorr) rCorr flowCost
    window center grad same coeff hu geom oldSize earlySize peakSize positive decay P
    (hUA.trans hAU) hAU hBudget peakPrice amplitude common pastAmplitude hLin hb hf hRadius hCut solution

end ChaplyginBlowup.Seed
