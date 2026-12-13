import ChaplyginBlowup.PreparedPacketCompleteChildFromPrefix
import ChaplyginBlowup.PreparedPacketTrialMarginsFromCommonCost
import ChaplyginBlowup.PreparedPacketPhaseMarginsFromClosedJets

/-! Apply the common-radius solver to one measured finite sum. Its Newton
neighborhood and exact child are returned together for that same sum. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight TimeSobolev Sobolev Newton Helmholtz Angle
set_option autoImplicit false

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
/-- The closed solution, actual correction and all the reads from that
correction, keeping the original finite graph as an explicit argument. -/
abbrev PreparedPacketCompleteChildOnGraph
    {T freq a Rcorr d D ν Cinv κ₀ Qmax ε Csolver : ℝ}
    (G dLow Bphys γ Cq Dq Cflow : ℝ)
    (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (hR : 1 ≤ Rcorr)
    (q bLin b N : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b)
    (Z : SpaceTime → SoundState) : Prop :=
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let p := zero_lt_one.trans_le hf
    let baseTrace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
    let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
    let Aop := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
    let Bop := weightedSoundBilinear hT.le p (zero_le_one.trans ha.le) (zero_lt_one.trans_le hR) b
      ((show 2 ≤ 5+10 by decide).trans ((Nat.add_le_add_right hLin 10).trans hb))
    ∃ (base : ScaledSoundCorrectionSpace hT.le p b) (v : SpaceTime → Space) (c : SpaceTime → ℝ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun z => (v z,c z)) Z S ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      (∀ t : I, (baseTrace base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a Rcorr x • soundPerturbation v c (t,x)) ∧
      baseTrace base = soundTraceReflection T (baseTrace base) ∧
      carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*
        carlemanOrderNorm G freq readout (angularFourierFactor • (Aop base+Bop base base)) ≤
          ENNReal.ofReal (Real.exp (2*G)) ∧
      ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε Csolver
        dLow Bphys G a Rcorr γ bLin b base ∧
      let u₀ (t : I) (x : Space) := soundPerturbation v c (t,x)
      ∃ (z : ScaledSoundCorrectionSpace hT.le p b) (u : Icc (0:ℝ) T → Space → AcousticFibre)
        (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
        let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
          fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
        let bound := freq^(-(N:ℝ)+Dq)
        SolvesOn flow T ∧
        (∀ x, flow.ρ 0 x = ((u₀ (leftEndpoint hT.le) x).fst+1)⁻¹) ∧
        (∀ x, (u (leftEndpoint hT.le) x).fst = (u₀ (leftEndpoint hT.le) x).fst) ∧
        (∀ (t : Icc (0:ℝ) T) x, flow.ρ t (-x) = flow.ρ t x ∧ flow.v t (-x) = -flow.v t x) ∧
        (∀ (t : Icc (0:ℝ) T) x, d ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ D ∧
          ‖(u t x).snd‖ ≤ ν*((u t x).fst+1)) ∧
        6 ≤ N ∧ Dq+(q:ℝ)+20 ≤ N ∧ 2*Cq+4 ≤ (N:ℝ) ∧ (Cq+γ)*G ≤ (N:ℝ)*Real.log freq ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤
          ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤ ENNReal.ofReal bound ∧
        scaledSoundCorrectionConstraint hT.le p b z = 0 ∧
        (∀ t, (baseTrace (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a Rcorr x • u t x) ∧
        ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
          (Icc 0 T ×ˢ (univ : Set Space)) ∧
        (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
        (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-u₀ t x) ∧
        (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => conjugatingWeight a Rcorr x • ζ i t x) ∧
        (∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t)) ∧
        (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ bound) ∧
        (∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
          conjugatingWeight a Rcorr x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ bound) ∧
        (∃ V : List Space → Trace T (HilbertSpatialL2 Space),
          (∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
          (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => (u t x).snd-(u₀ t x).snd) ∧
          ∀ m ≤ q, ‖spatialSobolevTraceSize V m (leftEndpoint hT.le)‖ ≤
            (((2:ℝ)^(q+1)*((2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)))/angularFourierFactor)*bound) ∧
        ∃ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace)
          (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε Csolver dLow Bphys G a Rcorr bLin cNew vNew Bg)
          (Φ : ℝ → Space ≃ₜ Space),
          let I := Icc (0:ℝ) T
          let S := I ×ˢ (univ : Set Space)
          let X (y : SpaceTime) := Φ y.1 y.2
          let Y (y : SpaceTime) := (Φ y.1).symm y.2
          ContDiff ℝ 2 cNew ∧ ContDiff ℝ 2 vNew ∧ ContDiffOn ℝ ∞ vNew S ∧
          Nonempty (ClosedBackgroundSobolevPath hT cNew 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT vNew 0) ∧
          (∀ (t : I) x, cNew (t,x) = (u t x).fst+1 ∧ vNew (t,x) = (u t x).snd) ∧
          EqOn X g.X S ∧ EqOn Y g.Y S ∧ (∀ x, X (0,x) = x) ∧ ClosedSlabFlowRegularity T X vNew ∧
          (∀ y ∈ S, ‖velocityJacobian X y‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X y‖ ≤ g.flow_bound) ∧
          (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
          (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => X (y.1,x)) y.2) S) ∧
          (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (y.1,x)) y.2) S) ∧
          ExactPacketWeightedFlowClass a Rcorr G Cflow Φ vNew u

set_option synthInstance.maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 55000000 in
/-- Select the common physical radius and apply the exact-child solver there.
The margins are derived from the finite fields and their normalized residual. -/
theorem exists_preparedPacket_completeChildOnGraph_of_commonCost : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T freq a P₀ ε η Rprev Rmean d D ν Cinv κ₀ Qmax Csolver εsolver : ℝ}
      {Btrial dLow Bphys γ Cq Dq Cflow : ℝ}
      {q bLin b Nmin N : ℕ}
      (hT : 0 < T) (hf₂ : 2 ≤ freq) (ha : 1 < a) (_ha' : |a| ≤ (3:ℝ)/2)
      (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (_hNmin : max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin)
      (_hN : Nmin ≤ N)
      (_estimate : PreparedPacketCompleteChildEstimate (d := d) (D := D) (ν := ν)
        (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        q bLin b hLin hb Btrial dLow Bphys γ εsolver Csolver Cq Dq Cflow Nmin)
      (Φ : ℝ → Space ≃ₜ Space) {normal ampDir v₀ : SpaceTime → Space} {c₀ φ : SpaceTime → ℝ}
      {K : Set Space} {amp : Icc (0:ℝ) T → ℝ} {f : ℝ → ℝ}
      (P : ClosedSoundProfilePrefix T a Rmean N N (fun z => Φ z.1 z.2) normal K (fun z => (v₀ z,c₀ z)) φ amp
        (fun z => (f z.2 • ampDir z.1,0)))
      (ψ : SpaceTime → ℝ) (C B Hparent Hψ : ℕ → ℝ)
      {Peak e W Kparent Klead U UA Ξ Ldata Λ Kc ℓ Lphys Dₐ Dphase F F₁ Jold Pfast Dgraph B₀ B₁ B₂ S₀ S₁ S₂ : ℝ}
      (Jl J₂ : ℝ≥0) (l : Space →L[ℝ] ℝ) (parentEnvelope : ℝ → ℝ),
    let hf : 1 ≤ freq := one_le_two.trans hf₂
    let G := 1+Real.log freq
    let Ysolver := Real.exp (Btrial*G)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let old (z : SpaceTime) : SoundState := (v₀ z,c₀ z)
    let X (z : SpaceTime) := Φ z.1 z.2
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Z (z : SpaceTime) := old z+∑ i ∈ Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let J (A : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1
      (profileSoundFibre A) j t m
    let A₀ := max P.A 33
    let Ader := (2:ℝ)^15*((2:ℝ)^15*(A₀+(1+A₀)))
    let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let Dφ := 1+‖toCov‖*B 0
    let Ctime := ∑ j ∈ range 3, Hψ j
    let secondSound (z : SpaceTime) := 2*⟪normal z,velocityJacobian v₀ z (ampDir z)⟫/(c₀ z*‖normal z‖^2)
    let lead (z : SpaceTime) := leadingPacketEnthalpyHessian (normal z) 1
      (⟪normal z,velocityJacobian v₀ z (ampDir z)⟫*deriv f (freq*φ z))
    let Lf := soundFibreEquiv.symm.toContinuousLinearMap
    let Cstate := 20+5*(N:ℝ)+‖Lf‖
    let Ccost := 67000+3*((N:ℝ)+1)+‖(snd ℝ Space ℝ).comp Lf‖+‖(fst ℝ Space ℝ).comp Lf‖
    let Ccurv := 17*(20+(2:ℝ)^16+16*‖(snd ℝ Space ℝ).comp Lf‖*(1+8*N)+4*Real.pi+N)
    let Crad := 6+(3:ℝ)^16+Real.log (3+15*(‖Lf‖*N*(1+8*N))+72*C₀*N)
    let Bflow := ‖Lf‖*(1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j))*weight 1 P.A P.r
    let r := (ℓ/2)*Lphys
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let Wrad := (ENNReal.ofReal T)^(3/4:ℝ)
    let budget (G : ℝ → ℝ) := eLpNorm G 1 μ+Wrad*eLpNorm G 4 μ
    let Bpkt := ENNReal.ofReal (2*r)+Wrad*(ENNReal.ofReal (2*r))^(1/4:ℝ)
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let HC := (∑ j ∈ range 4, (Hparent j+∑ i ∈ Icc 1 N, wt i j))+
      ∑ j ∈ range 3, |∑ k ∈ Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt|
    let quarter := Real.exp (Real.log freq/4)
    let Lmargins := max (max (4*Cstate) (max (4*Ccurv) (4*Ccost))*Ldata)
      (max ((Cstate+7)*Ldata) (1+Crad*((Ccost+1)*Ldata)+Λ))
    let L := preparedPacketPhaseGraphOrderCap P.A (2*P.r) Ctime HC P.r Dφ b
    1 ≤ Rmean → 0 < d → 0 ≤ ν → 0 < e → 0 < ε → d⁻¹ ≤ P₀ → D ≤ P₀ →
    ν*D+1 ≤ P₀ → Jold+Pfast+2 ≤ P₀ →
    1 ≤ Ξ → 1 ≤ U → UA ≤ U → Peak ≤ Real.exp U → P.CommonCostBound U UA → U ≤ Ldata*Ξ →
    0 ≤ Lphys → 0 < r → 0 ≤ Dₐ → 0 ≤ Dphase → 0 ≤ F → 0 ≤ Jold → 0 ≤ Pfast →
    (0 ≤ Dgraph ∧ Dgraph ≤ Real.exp U) →
    (0 ≤ B₀ ∧ B₀ ≤ Real.exp U) → (0 ≤ B₁ ∧ B₁ ≤ Real.exp U) → (0 ≤ B₂ ∧ B₂ ≤ Real.exp U) →
    F ≤ Real.exp U → (0 ≤ F₁ ∧ F₁ ≤ Real.exp U) →
    (0 ≤ S₀ ∧ S₀ ≤ Real.exp U) → (0 ≤ S₁ ∧ S₁ ≤ Real.exp U) → (0 ≤ S₂ ∧ S₂ ≤ Real.exp U) →
    Lmargins*Ξ ≤ Real.log freq →
    (e⁻¹ ≤ quarter ∧ quarter ≤ Ysolver ∧ P₀^276 ≤ quarter ∧ T ≤ quarter ∧ d⁻¹ ≤ quarter ∧ Dφ ≤ quarter) →
    (12/freq ≤ η ∧ 8/quarter ≤ η ∧ 0 ≤ Kparent ∧ 0 ≤ Klead ∧
      Kparent*T^2/Real.pi^2 ≤ 1-4*η ∧ Klead*T^2/Real.pi^2 ≤ η/2) →
    (ε ≤ εsolver ∧ ε^(4/3:ℝ) ≤ Qmax ∧ 0 < η ∧ η < 1/8 ∧ κ₀ ≤ η ∧
      2 ≤ P₀ ∧ T ≤ P₀ ∧ Csolver ≤ P₀ ∧ Cinv ≤ P₀ ∧ η⁻¹ ≤ P₀ ∧ massEstimateConstant ≤ P₀) →
    (Rprev ≤ P₀^276 ∧ Rmean ≤ P₀^276 ∧ P₀^276 ≤ Ysolver ∧ T⁻¹ ≤ Ysolver ∧
      ε⁻¹ ≤ Ysolver ∧ (1-ν)⁻¹ ≤ Ysolver ∧
      1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Ysolver) →
    ((0 < Rmean) ∧
      (0 ≤ Peak) ∧
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) ∧
      (L ≤ freq) ∧
      (Ader ≤ G) ∧
      (ContDiffOn ℝ ∞ old S) ∧
      (ContDiffOn ℝ ∞ φ S) ∧
      (ContDiffOn ℝ ∞ normal S) ∧
      (ContDiffOn ℝ ∞ ψ S)) →
    ((EqOn normal (spatialGradient φ) Si) ∧
      (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) ∧
      (EqOn (fun z => fderivWithin ℝ φ S z (1,0)) ψ S) ∧
      (EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S) ∧
      (∀ j, 0 ≤ B j) ∧
      (∀ j, 0 ≤ Hψ j) ∧
      (∀ j ≤ 2, 0 ≤ C j) ∧
      (∀ j ≤ 3, 0 ≤ Hparent j)) →
    ((∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) ∧
      (∀ (t : I) j, j ≤ 2 → ∀ m x,
      ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
        B j*weight (m+j) P.A P.r) ∧
      (ProfileTotalJetBound T normal 2 0 P.A P.r B) ∧
      (ProfileTotalJetBound T ψ 2 0 P.A P.r Hψ) ∧
      (ClosedProfileCylinderBounds T a Rmean P.A P.r 3 (fun _ => 1)
      ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent) ∧
      (∀ z ∈ S, old (soundSpaceReflect z) = soundStateReflect (old z)) ∧
      (∀ z ∈ S, φ (soundSpaceReflect z) = -φ z) ∧
      (∀ i ∈ Finset.Icc 1 N, ∀ z ∈ Ω,
      P.mean i (soundSpaceReflect z.1)+P.oscillation i (soundProfileInputReflect z) =
        soundStateReflect (P.mean i z.1+P.oscillation i z))) →
    (∀ j ≤ 2, C j ≤ Real.exp U ∧ B j ≤ Real.exp U) →
    (∀ j ≤ 3, Hparent j ≤ Real.exp U) →
    (∀ z ∈ S, d+2*e ≤ c₀ z ∧ c₀ z ≤ D-2*e ∧ ‖v₀ z‖+2*(1+ν)*e ≤ ν*c₀ z) →
    ClosedSlabFlowRegularity T X v₀ → (∀ x, Φ 0 x = x) →
    (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
    ContDiffOn ℝ ∞ ampDir S → ContDiff ℝ ∞ f →
    ((∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ Jl ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ Jl) ∧
      (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (Φ t : Space → Space) x‖ ≤ J₂) ∧
      (∀ (t : I) y, φ (t,X (t,y)) = l y) ∧
      (∀ (t : I) x, ⟪normal (t,x),ampDir (t,x)⟫ = 0) ∧
      (1 ≤ W) ∧
      (T ≤ Real.exp W) ∧
      (‖l‖ ≤ Real.exp W) ∧
      ((Jl:ℝ) ≤ Real.exp W) ∧
      (((Jl^2*J₂:ℝ≥0):ℝ) ≤ Real.exp W) ∧
      ((Real.toNNReal (5*Bflow):ℝ) ≤ Real.exp W) ∧
      (2+((Finset.Icc 3 N).card:ℝ) ≤ Real.exp W) ∧
      (11*W ≤ Real.log freq)) →
      (∀ z ∈ S, normal z ≠ 0) →
      (∀ z ∈ S, DifferentiableAt ℝ c₀ z ∧ DifferentiableAt ℝ v₀ z ∧ ‖fderiv ℝ c₀ z‖ ≤ Kc) →
      (∀ z ∈ Si, ‖velocityJacobian v₀ z‖ ≤ Jold) →
      (∀ z ∈ Si, ‖fderiv ℝ ampDir z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dphase ∧
        |deriv f (freq*φ z)| *‖ampDir z‖*‖fderiv ℝ φ z‖ ≤ Pfast) →
      Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
      (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
      (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = secondSound z*normalizedPrimitive (2*Real.pi) f β) →
      (∀ (t : I) x, |secondSound (t,x)| ≤ B₀ ∧ ‖gradient (fun y => secondSound (t,y)) x‖ ≤ B₁ ∧
        ‖fderiv ℝ (gradient (fun y => secondSound (t,y))) x‖ ≤ B₂) →
      (∀ (t : I) x i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ (t,y))) x‖ ≤ Dgraph^i) →
      (∀ (t : I) x, |c₀ (t,x)| ≤ S₀ ∧ ‖gradient (fun y => c₀ (t,y)) x‖ ≤ S₁ ∧
        ‖fderiv ℝ (gradient (fun y => c₀ (t,y))) x‖ ≤ S₂) →
      (∀ (t : I) (x q : Space),
        ⟪fderiv ℝ (gradient (fun y : Space => (1-(c₀ (t,y))^2)/2)) x q,q⟫ ≤ Kparent*‖q‖^2) →
      (∀ (t : I) (x q : Space), ⟪lead (t,x) q,q⟫ ≤ Klead*‖q‖^2) →
      K ⊆ Metric.closedBall 0 (ℓ/2) →
      (∀ (t : I) y, ‖X (t,y)‖ ≤ Lphys*‖y‖) →
      Measurable parentEnvelope → AntitoneOn parentEnvelope (Ioi 0) → (∀ y, 0 ≤ parentEnvelope y) →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c₀ v₀ (t,x) i ≤ parentEnvelope ‖x‖) →
      budget parentEnvelope ≤ ENNReal.ofReal (ε/2) → ENNReal.ofReal (2*Pfast)*Bpkt ≤ ENNReal.ofReal (ε/8) →
      (F*Dₐ ≤ Real.exp U ∧ 1+Dphase ≤ Real.exp U ∧ d⁻¹ ≤ Real.exp U ∧
        ν*D ≤ Real.exp U ∧ Kc ≤ Real.exp U ∧ T ≤ Real.exp U ∧ 2*r ≤ Real.exp U ∧ Rmean ≤ Real.exp U ∧
        1+(a-1)⁻¹ ≤ Real.exp U ∧ 1+(4*a-1)⁻¹ ≤ Real.exp U) →
      Real.log (ε/8)⁻¹ ≤ Λ*Ξ →
    ∃ (Rcorr : ℝ) (hR : 1 ≤ Rcorr),
      Rprev ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ P₀^276 ∧
      PreparedPacketCompleteChildOnGraph (d := d) (D := D) (ν := ν) (Cinv := Cinv)
      (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
      G dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b N hLin hb Z := by
  obtain ⟨C₀,hC₀,margins⟩ := ClosedSoundProfilePrefix.phaseGraph_trialMargins_of_commonCost
  refine ⟨C₀,hC₀,?_⟩
  intro T freq a P₀ ε η Rprev Rmean d D ν Cinv κ₀ Qmax Csolver εsolver
    Btrial dLow Bphys γ Cq Dq Cflow q bLin b Nmin N hT hf₂ ha ha' hLin hb hNmin hN estimate
    Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ Peak e W Kparent Klead U UA Ξ Ldata Λ Kc ℓ Lphys
    Dₐ Dphase F F₁ Jold Pfast Dgraph B₀ B₁ B₂ S₀ S₁ S₂ Jl J₂ l parentEnvelope
    hf G Ysolver I S Si Ω old X V Z J A₀ Ader toCov Dφ Ctime secondSound lead Lf Cstate Ccost Ccurv Crad Bflow
    r μ Wrad budget Bpkt wt HC quarter Lmargins L
    hRmean hd hν he hε hdP hDP hVP hJP hΞ hU hAU hPeakU hCommon hData hL hr hDₐ hDphase hF hJold hFast
    hDgraph hB₀ hB₁ hB₂ hFbig hF₁ hS₀ hS₁ hS₂ hMarginGate hQuarter hCurvatureGate hLow hLowPay
    hProfile hEquations hArrays hArrayCosts hParentCosts hState hFlow hInit hFaces hAmpDir hfSmooth hFlowData
    hNonzero hDiff hOldSpeed hWave hPeriod hMean hAngle hAngle' hSound hSoundJets hGraphJets hSoundBounds
    hSigned hLeading hK hDistortion hMeasure hMono hNonneg hParentRad hBudget hFastRad hCosts hInverse
  have profile := hProfile
  have equations := hEquations
  have arrays := hArrays
  obtain ⟨_,hPeak,hAmp,_,_,hOld,hφ,hn,hψ⟩ := profile
  obtain ⟨hGrad,hCov,hTime,hExact,hB,hHψ,hCnonneg,hHparent⟩ := equations
  obtain ⟨hOldJet,hNormalJet,hTotalNormal,hTotalTime,hParentJet,_,_,_⟩ := arrays
  obtain ⟨heQuarter,hQuarterY,hPquarter,hTquarter,hdQuarter,hPhaseQuarter⟩ := hQuarter
  obtain ⟨hMassGate,hTailGate,hKparent,hKlead,hKparentPay,hKleadPay⟩ := hCurvatureGate
  let Jcap := Jold+Pfast+1
  let rem := Real.exp (Ccurv*U)
  have hTwo : 2 ≤ N := (by decide : 2 ≤ 6).trans ((le_max_left _ _).trans (hNmin.trans hN))
  have hv : ContDiffOn ℝ ∞ v₀ S := hOld.fst
  have hc : ContDiffOn ℝ ∞ c₀ S := hOld.snd
  have hNormal (t : I) (x : Space) : normal (t,x) = gradient (fun y => φ (t,y)) x :=
    (hasGradientAt_iff_hasFDerivAt.mpr (hCov t x)).gradient.symm
  have hCB : ∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U) :=
    fun j hj => ⟨⟨hCnonneg j hj,(hArrayCosts j hj).1⟩,hB j,(hArrayCosts j hj).2⟩
  have hParent : ∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U :=
    fun j hj => ⟨hHparent j hj,hParentCosts j hj⟩
  let Y (z : SpaceTime) := (Φ z.1).symm z.2
  have hXY (t : I) (x : Space) : X (t,Y (t,x)) = x := (Φ t).apply_symm_apply x
  have data := @margins T a Rmean freq Peak U UA Ξ Ldata Λ d D ν ε e P₀ Kc ℓ Lphys Dₐ Dphase F F₁ Jold Pfast
    Kparent Klead Dgraph B₀ B₁ B₂ S₀ S₁ S₂ N X normal ampDir v₀ c₀ φ K f amp P
    hT hTwo ha ha' hRmean hf hd hν he hε hdP hDP hVP hJP hPeak hAmp hΞ hU hAU hPeakU hCommon hData
    hL hr hDₐ hDphase hF hJold hFast hDgraph hB₀ hB₁ hB₂ hFbig hF₁ hS₀ hS₁ hS₂
    Y parentEnvelope C B Hparent hMarginGate heQuarter hv hc hAmpDir hn hφ hfSmooth hGrad hNormal hExact
    hCB hParent hOldJet hNormalJet hParentJet hState hNonzero hDiff hOldSpeed hWave hPeriod hMean hAngle hAngle'
    hSound hSoundJets hGraphJets hSoundBounds hSigned hLeading hK hXY hDistortion hMeasure hMono hNonneg
    hParentRad hBudget hFastRad hCosts hInverse
  obtain ⟨_,hClose,hSpeed,hJcap,hJsmall,hJpow,hRem,_,hRemPay,hYq,hScale,hMass,hMom,_,_,_,hVel,hHess,hRadial⟩ := data
  have hPhase := (preparedPacket_phaseMargins_of_closedJets hT P.exponent_nonneg P.radius_one_le hU
    ((le_add_of_nonneg_left zero_le_one).trans (hCommon.1.trans hAU)) hCommon.2.1 B Hψ hB hHψ (hCB 0 (by decide)).2.2
    hφ hn hψ hCov hTime hTotalNormal hTotalTime).1
  obtain ⟨hεmax,hQ,hη,hηmax,hκ,hP₀,hTcap,hCcap,hIcap,hηcap,hMassCap⟩ := hLow
  obtain ⟨hPrev,hMeanRadius,hPrice,hInvT,hInvε,hInvν,hWeight⟩ := hLowPay
  obtain ⟨Rcorr,hR,hRprevCorr,hRmeanCorr,hTR,hRhi,solve⟩ :=
    @estimate T freq a P₀ ε η Rprev Rmean hT hf₂ ha ((le_abs_self a).trans ha') hε hεmax hQ hη hηmax hκ
      hP₀ hTcap hdP hDP hCcap hIcap hηcap hMassCap hPrev hMeanRadius hPrice hInvT hInvε hInvν hWeight
  refine ⟨Rcorr,hR,hRprevCorr,hRmeanCorr,hTR,hRhi,?_⟩
  unfold PreparedPacketCompleteChildAtRadius at solve
  exact @solve N hN Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ Peak e quarter Jcap W rem Kparent Klead Jl J₂ l
    hProfile hEquations hArrays
    ⟨he,heQuarter.trans hQuarterY,hState,hClose,hSpeed,hFlow,hInit,hFaces⟩ hFlowData
    ⟨hYq,hScale,hMassGate,hTailGate,hJcap,hJsmall,hJpow.trans hPquarter,hRem,hRemPay⟩
    ⟨hKparent,hKlead,hKparentPay,hKleadPay,hTquarter,hdQuarter,hPhaseQuarter,hMass,hMom⟩
    ⟨hPhase,hVel,hHess,hRadial⟩

end ChaplyginBlowup.Acoustic
