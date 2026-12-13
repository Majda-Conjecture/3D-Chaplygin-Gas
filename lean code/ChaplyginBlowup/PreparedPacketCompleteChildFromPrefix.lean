import ChaplyginBlowup.PreparedPacketNewtonFromCompletedPrefix
import ChaplyginBlowup.ManuscriptExactPacketInitialRadialAndFlowClasses

/-! Choose the common radius for the measured finite graph, and retain the
initial traces and full weighted regularity of its one exact child. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev Sobolev Newton Helmholtz

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedVariables false in
/-- The exact child of the measured finite prefix at the common radius.
The original radial allowance, initial traces, and full flow classes persist. -/
@[irreducible] def PreparedPacketCompleteChildAtRadius
    {T freq a P₀ ε η Rmean Rcorr d D ν Cinv κ₀ Qmax Csolver : ℝ}
    (G Y dLow Bphys γ Cq Dq Cflow : ℝ)
    (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (hR : 1 ≤ Rcorr)
    (q bLin b Nmin : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) : Prop :=
    ∀ {N : ℕ} (hN : Nmin ≤ N) (Φ : ℝ → Space ≃ₜ Space)
      {normal ampDir v₀ : SpaceTime → Space} {c₀ φ : SpaceTime → ℝ}
      {K : Set Space} {amp : Icc (0:ℝ) T → ℝ} {f : ℝ → ℝ}
      (P : ClosedSoundProfilePrefix T a Rmean N N (fun z => Φ z.1 z.2) normal K (fun z => (v₀ z,c₀ z)) φ amp
        (fun z => (f z.2 • ampDir z.1,0)))
      (ψ : SpaceTime → ℝ) (C B Hparent Hψ : ℕ → ℝ)
      {Peak e Yq Jcap W remainder Kparent Klead : ℝ}
      (Jl J₂ : ℝ≥0) (l : Space →L[ℝ] ℝ),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let old (z : SpaceTime) : SoundState := (v₀ z,c₀ z)
    let X (z : SpaceTime) := Φ z.1 z.2
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
    let Z (z : SpaceTime) := old z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let J (A : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1
      (profileSoundFibre A) j t m
    let A₀ := max P.A 33
    let Ader := (2:ℝ)^15*((2:ℝ)^15*(A₀+(1+A₀)))
    let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let Dφ := 1+‖toCov‖*B 0
    let Ctime := ∑ j ∈ Finset.range 3, Hψ j
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ Finset.Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
    let L := preparedPacketPhaseGraphOrderCap P.A (2*P.r) Ctime HC P.r Dφ b
    let Cmass := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(HC*weight 1 P.A P.r)
    let Cmom := ‖(fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(4*(HC*weight 2 P.A P.r))
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, wt i j
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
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
    ((0 < e) ∧
      (e⁻¹ ≤ Y) ∧
      (∀ z ∈ S, d+2*e ≤ c₀ z ∧ c₀ z ≤ D-2*e ∧ ‖v₀ z‖+2*(1+ν)*e ≤ ν*c₀ z) ∧
      ((N:ℝ)*Bflow*freq⁻¹ ≤ e) ∧
      (∀ z ∈ S, ‖(Z z).fst‖+1 ≤ P₀) ∧
      (ClosedSlabFlowRegularity T X v₀) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space))) →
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
    ((1 ≤ Yq) ∧
      (Yq^4 = freq) ∧
      (12/freq ≤ η) ∧
      (8/Yq ≤ η) ∧
      (0 ≤ Jcap) ∧
      (Jcap+1 ≤ P₀) ∧
      (Jcap ≤ Yq) ∧
      (0 ≤ remainder) ∧
      (remainder ≤ Yq)) →
    ((0 ≤ Kparent) ∧
      (0 ≤ Klead) ∧
      (Kparent*T^2/Real.pi^2 ≤ 1-4*η) ∧
      (Klead*T^2/Real.pi^2 ≤ η/2) ∧
      (T ≤ Yq) ∧
      (d⁻¹ ≤ Yq) ∧
      (Dφ ≤ Yq) ∧
      (Cmass ≤ Yq) ∧
      (Cmom ≤ Yq)) →
    ((∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ Dφ) ∧
      (∀ (v : SpaceTime → Space), ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ Z) S →
      ∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ Jcap) ∧
      (∀ (c : SpaceTime → ℝ), ContDiff ℝ 2 c → EqOn c (Prod.snd ∘ Z) S →
      ∀ (t : I) (x q : Space),
        ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (c z)⁻¹))) (t,x) q,q⟫ ≤
          (Kparent+Klead+remainder*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2) ∧
      (∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiff ℝ 2 c → ContDiff ℝ 2 v →
      EqOn (fun z => (v z,c z)) Z S →
      ∃ envelope : ℝ → ℝ, Measurable envelope ∧ AntitoneOn envelope (Ioi 0) ∧ (∀ r, 0 ≤ envelope r) ∧
        (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ envelope ‖x‖) ∧
        eLpNorm envelope 1 (volume.restrict (Ioi 0))+
          (ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm envelope 4 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (3*ε/4))) →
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

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 18000000 in
private abbrev PreparedPacketFixedRadiusCompleteSolver
    {T freq a R d D ν Cinv κ₀ Qmax ε C : ℝ}
    (G dLow Bphys γ Cq Dq Cflow : ℝ)
    (hT : 0 < T) (hf : 1 ≤ freq) (hR : 1 ≤ R) (ha : 0 ≤ a)
    (q bLin b Nmin : ℕ) (hb : bLin+10 ≤ b) : Prop :=
      ∀ N : ℕ, Nmin ≤ N →
      let p := zero_lt_one.trans_le hf
      let E := ScaledSoundCorrectionSpace hT.le p b
      let F := Trace T EnergySpace
      let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let Q (m : ℕ) : ScaledSoundSourceSpace hT.le p (b+m) →L[ℝ] F :=
        scaledSoundSourceNewtonReadout hT.le p (b+m)
      let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      let A := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
      let B := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hR) b (by omega)
      let AL : E →L[ℝ] F := angularFourierFactor • A
      let BB : E →L[ℝ] E →L[ℝ] F := angularFourierFactor • B
      ∀ (base : E) (u₀ : Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ t, Continuous (u₀ t)) →
      (∀ t, (W base t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u₀ t x) →
      W base = soundTraceReflection T (W base) →
      carlemanOrderNorm G freq P base+ENNReal.ofReal (freq^N)*
        carlemanOrderNorm G freq Q (AL base+BB base base) ≤ ENNReal.ofReal (Real.exp (2*G)) →
      ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base →
      ∃ (z : E) (u : Icc (0:ℝ) T → Space → AcousticFibre)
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
        carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤
          ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal bound ∧
        scaledSoundCorrectionConstraint hT.le p b z = 0 ∧
        (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) ∧
        ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
          (Icc 0 T ×ˢ (univ : Set Space)) ∧
        (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
        (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-u₀ t x) ∧
        (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => conjugatingWeight a R x • ζ i t x) ∧
        (∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t)) ∧
        (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ bound) ∧
        (∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
          conjugatingWeight a R x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ bound) ∧
        (∃ V : List Space → Trace T (HilbertSpatialL2 Space),
          (∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
          (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => (u t x).snd-(u₀ t x).snd) ∧
          ∀ m ≤ q, ‖spatialSobolevTraceSize V m (leftEndpoint hT.le)‖ ≤
            (((2:ℝ)^(q+1)*((2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)))/angularFourierFactor)*bound) ∧
        ∃ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace)
          (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
          (Φ : ℝ → Space ≃ₜ Space),
          let I := Icc (0:ℝ) T
          let S := I ×ˢ (univ : Set Space)
          let X (y : SpaceTime) := Φ y.1 y.2
          let Y (y : SpaceTime) := (Φ y.1).symm y.2
          ContDiff ℝ 2 c ∧ ContDiff ℝ 2 v ∧ ContDiffOn ℝ ∞ v S ∧
          Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
          (∀ (t : I) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) ∧
          EqOn X g.X S ∧ EqOn Y g.Y S ∧ (∀ x, X (0,x) = x) ∧ ClosedSlabFlowRegularity T X v ∧
          (∀ y ∈ S, ‖velocityJacobian X y‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X y‖ ≤ g.flow_bound) ∧
          (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
          (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => X (y.1,x)) y.2) S) ∧
          (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (y.1,x)) y.2) S) ∧
          ExactPacketWeightedFlowClass a R G Cflow Φ v u

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
private theorem completeChild_after_trial_at_radius
    {T freq a P₀ ε η Rmean Rcorr d D ν Cinv κ₀ Qmax Csolver G Y dLow Bphys γ Cq Dq Cflow : ℝ}
    {q bLin b Nmin : ℕ} (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (hR : 1 ≤ Rcorr)
    (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b)
    (hOrder : max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin)
    (build : PreparedPacketTrialAtRadius (T := T) (freq := freq) (a := a) (P₀ := P₀)
      (ε := ε) (η := η) (Rmean := Rmean) (Rcorr := Rcorr) (d := d) (D := D) (ν := ν)
      (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax) (Csolver := Csolver)
      G Y dLow Bphys γ hT hf ha hR bLin b hLin (by omega))
    (solve : PreparedPacketFixedRadiusCompleteSolver (T := T) (freq := freq) (a := a) (R := Rcorr)
      (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (C := Csolver)
      G dLow Bphys γ Cq Dq Cflow hT hf hR (zero_le_one.trans ha.le) q bLin b Nmin hb) :
    PreparedPacketCompleteChildAtRadius (T := T) (freq := freq) (a := a) (P₀ := P₀)
      (ε := ε) (η := η) (Rmean := Rmean) (Rcorr := Rcorr) (d := d) (D := D) (ν := ν)
      (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax) (Csolver := Csolver)
      G Y dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b Nmin hLin hb := by
  unfold PreparedPacketTrialAtRadius at build
  unfold PreparedPacketCompleteChildAtRadius
  intros N hN Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ Peak e Yq Jcap W
    remainder Kparent Klead Jl J₂ l I S Si Ω old X V Q Z J A₀ Ader toCov Dφ Ctime wt Sc Rc HC L
    Cmass Cmom Bword Bflow hProfile hEquations hArrays hStateData hFlowData hQuarterData hCurvatureData hPhysicalData
    p baseTrace lower readout Aop Bop
  have hSix : 6 ≤ N := (le_max_left _ _).trans (hOrder.trans hN)
  have trialAtPrefix := @build N hSix Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ
    Peak e Yq Jcap W remainder Kparent Klead Jl J₂ l
  have trial := trialAtPrefix hProfile hEquations hArrays hStateData hFlowData hQuarterData hCurvatureData hPhysicalData
  obtain ⟨base,v,c,hv,hc,hAgree,hPc,hPv,hRep,hRef,hCarleman,narrow⟩ := trial
  let u₀ (t : I) (x : Space) := soundPerturbation v c (t,x)
  have hSlice (t : I) : Continuous (u₀ t) := energyPairMap.continuous.comp
    (((hc.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).prodMk
      (hv.continuous.comp (continuous_const.prodMk continuous_id)))
  have applyToBase := @solve N hN base u₀ hSlice hRep hRef
  have hResult := applyToBase (by simpa only [smul_apply, ← smul_add] using hCarleman) narrow
  exact ⟨base,v,c,hv,hc,hAgree,hPc,hPv,hRep,hRef,hCarleman,narrow,hResult⟩


set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
/-- The physical estimate shared by the uniform and fixed-order forms. -/
abbrev PreparedPacketCompleteChildEstimate {d D ν Cinv κ₀ Qmax : ℝ}
    (q bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b)
    (Btrial dLow Bphys γ εsolver Csolver Cq Dq Cflow : ℝ) (Nmin : ℕ) : Prop :=
  ∀ {T freq a P₀ ε η Rprev Rmean : ℝ} (hT : 0 < T) (hf₂ : 2 ≤ freq),
  let hf : 1 ≤ freq := one_le_two.trans hf₂
  let G := 1+Real.log freq
  let Y := Real.exp (Btrial*G)
  (ha : 1 < a) → a ≤ (3:ℝ)/2 →
  0 < ε → ε ≤ εsolver → ε^(4/3:ℝ) ≤ Qmax → 0 < η → η < 1/8 → κ₀ ≤ η →
  2 ≤ P₀ → T ≤ P₀ → d⁻¹ ≤ P₀ → D ≤ P₀ → Csolver ≤ P₀ →
  Cinv ≤ P₀ → η⁻¹ ≤ P₀ → massEstimateConstant ≤ P₀ →
  Rprev ≤ P₀^276 → Rmean ≤ P₀^276 → P₀^276 ≤ Y →
  T⁻¹ ≤ Y → ε⁻¹ ≤ Y → (1-ν)⁻¹ ≤ Y →
  1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Y →
  ∃ (Rcorr : ℝ) (hR : 1 ≤ Rcorr), Rprev ≤ Rcorr ∧ Rmean ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ P₀^276 ∧
  PreparedPacketCompleteChildAtRadius (T := T) (freq := freq) (a := a) (P₀ := P₀)
    (ε := ε) (η := η) (Rmean := Rmean) (Rcorr := Rcorr) (d := d) (D := D) (ν := ν)
    (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax) (Csolver := Csolver)
    G Y dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b Nmin hLin hb

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
/-- Fix one low inverse allowance before choosing the retained order of
the completed prefix. The same result reads the exact child's initial trace
and flow classes from the correction on that prefix. -/
theorem exists_completeChild_of_completedPrefix_uniformLowConstants
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax d D ν : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (bLin : ℕ) (hLin : 5 ≤ bLin) :
    let B₀ := 7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)
    let Btrial := B₀+5
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    ∃ εsolver Csolver : ℝ, 0 < εsolver ∧ 0 < Csolver ∧
    ∀ (q b : ℕ) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b),
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∃ (Cq Dq Cflow : ℝ) (Nmin : ℕ), 0 < Cq ∧ 1 ≤ Cflow ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    PreparedPacketCompleteChildEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        q bLin b hLin hb Btrial dLow Bphys γ εsolver Csolver Cq Dq Cflow Nmin := by
  intros B₀ Btrial d₀ k₀ dLow
  have hD₀ : 0 ≤ D := hd.le.trans hD
  have hCinv := zero_lt_one.trans_le hi
  have hdLow : 1 ≤ dLow := by
    dsimp only [dLow]
    exact_mod_cast (show 1 ≤ max d₀ (max k₀ 2)+1 from Nat.le_add_left 1 _)

  obtain ⟨εsolver,Csolver,hεsolver,hCsolver,pick⟩ :=
    exists_manuscriptExactPacketStateFlow_with_initialRadialAndFlowClasses_at_frequency_uniformLowConstants
      basis hd hD hν hν₁ hCinv hk₀ hQmax bLin hLin dLow hdLow
  refine ⟨εsolver,Csolver,hεsolver,hCsolver,?_⟩
  intro q b hb hq
  have hb₈ : bLin+8 ≤ b := by omega
  have trials := @exists_preparedPacket_trial_of_completedPrefix Cinv κ₀ Qmax d D ν
    hi hk₀.le hd hD₀ hν hν₁ bLin b hLin hb₈
  obtain ⟨Bphys,γ,hBphys,hγ,chooseTrial⟩ := trials
  obtain ⟨Cq,Dq,Cflow,Nmin,hCq,hCflow,hDq,hOrder,solve⟩ :=
    pick q b hb hq (Bphys := Bphys) hBphys hγ.le
  refine ⟨Bphys,γ,hBphys,hγ,Cq,Dq,Cflow,Nmin,hCq,hCflow,hDq,hOrder,?_⟩
  unfold PreparedPacketCompleteChildEstimate
  intros T freq a P₀ ε η Rprev Rmean hT hf₂ hf G Y ha ha' hε hεle hQ hη hη₈ hκ hP₀ hTcap
    hdcap hDcap hCcap hIcap hηcap hMasscap hPrev hMean hPrice hInvT hInvε hInvν hWeight
  obtain ⟨Rcorr,hR,hRprevCorr,hRmeanCorr,hTR,hRhi,build⟩ := @chooseTrial T freq a P₀ ε Csolver η Rprev Rmean hT hf ha ha' hε hCsolver.le hQ hη hη₈ hκ
    hP₀ hTcap hdcap hDcap hCcap hIcap hηcap hMasscap hPrev hMean hPrice hInvT hInvε hInvν hWeight
  refine ⟨Rcorr,hR,hRprevCorr,hRmeanCorr,hTR,hRhi,?_⟩
  have solveAtRadius := @solve T a Rcorr freq ε hT hf₂ hεle (zero_le_one.trans ha.le) ha' hR hTR
  exact completeChild_after_trial_at_radius hT hf ha hR hLin hb hOrder build solveAtRadius

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem exists_completeChild_of_completedPrefix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax d D ν : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (q bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let B₀ := 7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)
    let Btrial := B₀+5
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∃ (εsolver Csolver Cq Dq Cflow : ℝ) (Nmin : ℕ),
      0 < εsolver ∧ 0 < Csolver ∧ 0 < Cq ∧ 1 ≤ Cflow ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    PreparedPacketCompleteChildEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        q bLin b hLin hb Btrial dLow Bphys γ εsolver Csolver Cq Dq Cflow Nmin := by
  intros B₀ Btrial d₀ k₀ dLow
  obtain ⟨εsolver,Csolver,hεsolver,hCsolver,pick⟩ :=
    exists_completeChild_of_completedPrefix_uniformLowConstants basis hi hk₀ hQmax hd hD hν hν₁ bLin hLin
  obtain ⟨Bphys,γ,hBphys,hγ,Cq,Dq,Cflow,Nmin,hCq,hCflow,hDq,hOrder,solve⟩ := pick q b hb hq
  exact ⟨Bphys,γ,hBphys,hγ,εsolver,Csolver,Cq,Dq,Cflow,Nmin,hεsolver,hCsolver,hCq,hCflow,hDq,hOrder,solve⟩

end ChaplyginBlowup.Acoustic
