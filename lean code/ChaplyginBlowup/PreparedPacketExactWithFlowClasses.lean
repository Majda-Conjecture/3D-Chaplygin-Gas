import ChaplyginBlowup.PreparedPacketExactFromCompletedPrefix
import ChaplyginBlowup.ManuscriptExactFlowClassesFromPacketAccuracy

/-! Retain quantitative full-flow classes for the same exact child
that the completed finite packet produces. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev Sobolev Newton Helmholtz

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 19000000 in
/-- The closed weighted classes of the same state and both particle maps,
including the two time derivatives and the inverse Jacobian. -/
def ExactPacketWeightedFlowClass {T : ℝ} (a R G Cflow : ℝ)
    (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space)
    (u : Icc (0:ℝ) T → Space → AcousticFibre) : Prop :=
      let I := Icc (0:ℝ) T
      let X (w : SpaceTime) := Φ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let X₁ (w : SpaceTime) := v (flowLift X w)
      let X₂ (w : SpaceTime) := materialDerivative v v (flowLift X w)
      let Y₁ (w : SpaceTime) := -(velocityJacobian Y w (v w))
      let Y₂ (w : SpaceTime) := -(velocityJacobian Y₁ w (v w))-velocityJacobian Y w (directional (1,0) v w)
      let M := velocityJacobian v ∘ flowLift X
      let Jrate := materialDerivative v (velocityJacobian v) ∘ flowLift X
      let F := velocityJacobian X
      let Q := inverseFlowJacobian X
      let F₁ (w : SpaceTime) := M w*F w
      let F₂ (w : SpaceTime) := (Jrate w+M w*M w)*F w
      let Q₁ (w : SpaceTime) := -(Q w*M w)
      let Q₂ (w : SpaceTime) := Q w*(M w*M w-Jrate w)
      let Ux : Fin 2 → Fin 3 → SpaceTime → Space :=
        ![![(fun w => X w-w.2),X₁,X₂],![(fun w => Y w-w.2),Y₁,Y₂]]
      let UJ : Fin 2 → Fin 3 → SpaceTime → (Space →L[ℝ] Space) :=
        ![![(fun w => F w-1),F₁,F₂],![(fun w => Q w-1),Q₁,Q₂]]
      let weightedJet {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
          (f : Space → A) (m : ℕ) (i : Fin m → Fin 3) :=
        orderedDerivative ((List.ofFn i).map axis) (fun y => χ y • f y)
      let normAtOrder {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : Space → A) (m : ℕ) :=
        Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
          ∑ i : Fin k → Fin 3, (lpNorm (weightedJet f k i) 2 volume)^2)
      ∃ (ζ : Fin 3 → ℝ → Space → AcousticFibre) (H A : ℝ),
      1 ≤ H ∧ 0 ≤ A ∧ Real.log H+Real.log 1+A ≤ Cflow*G ∧
      (∀ (t : I) x, ζ 0 t x = u t x) ∧
      (∀ (h : Fin 2) t x, HasDerivAt (fun s => ζ h.castSucc s x) (ζ h.succ t x) t) ∧
      (∀ (h : Fin 3) (t : I),
        let f := ζ h t
        (∀ m i, MemLp (weightedJet f m i) 2 volume) ∧
        (∀ m, let J (x : Space) := orderedWordJet axis f x m
          MemLp J 2 μ ∧ lpNorm J 2 μ ≤ H*weight m A 1) ∧
        ∀ (m : ℕ) x, normAtOrder f m+χ x*‖orderedWordJet axis f x m‖ ≤ H*weight m A 1) ∧
      (∀ (j h : Fin 2) (t : I) x,
        HasDerivWithinAt (fun s => Ux j h.castSucc (s,x)) (Ux j h.succ (t,x)) I t ∧
        HasDerivWithinAt (fun s => UJ j h.castSucc (s,x)) (UJ j h.succ (t,x)) I t) ∧
      ∀ (j : Fin 2) (h : Fin 3) (t : I),
        let η (x : Space) := Ux j h (t,x)
        let A₀ (x : Space) := UJ j h (t,x)
        let Aentries := spatialOperatorEntries ∘ A₀
        (∀ m i, MemLp (weightedJet η m i) 2 volume ∧ MemLp (weightedJet Aentries m i) 2 volume) ∧
        (∀ m, let J (x : Space) := orderedWordJet axis η x m
          let M (x : Space) := orderedWordJet axis Aentries x m
          (MemLp J 2 μ ∧ lpNorm J 2 μ ≤ H*weight m A 1) ∧
          (MemLp M 2 μ ∧ lpNorm M 2 μ ≤ H*weight m A 1)) ∧
        ∀ (m : ℕ) x,
          normAtOrder η m+χ x*‖orderedWordJet axis η x m‖ ≤ H*weight m A 1 ∧
          normAtOrder Aentries m+χ x*‖orderedWordJet axis Aentries x m‖ ≤ H*weight m A 1

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 19000000 in
set_option linter.unusedVariables false in
/-- The closed exact result of the completed prefix together with the full
weighted classes of that result, with the original parameters fixed. -/
@[irreducible] def PreparedPacketExactWithFlowClassAtRadius
    {T freq a P₀ ε η Rmean Rcorr d D ν Cinv κ₀ Qmax Csolver εsolver : ℝ}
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
      let u₀ (t : I) (x : Space) := soundPerturbation v c (t,x)
      ∃ (z : ScaledSoundCorrectionSpace hT.le p b) (u : Icc (0:ℝ) T → Space → AcousticFibre)
        (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
        let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
          fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
        let bound := freq^(-(N:ℝ)+Dq)
        SolvesOn flow T ∧
        (∀ x, flow.ρ 0 x = ((u₀ (leftEndpoint hT.le) x).fst+1)⁻¹) ∧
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
        ∃ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace)
          (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax εsolver Csolver dLow Bphys G a Rcorr bLin cNew vNew Bg)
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
          ExactPacketWeightedFlowClass (T := T) a Rcorr G Cflow Φ vNew u

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 22000000 in
theorem exists_preparedPacket_exactWithFlowClass_at_radius
    {dLow Bphys : ℝ} (hLow : 0 ≤ dLow) (hPhys : 0 ≤ Bphys) :
    ∃ Cflow : ℝ, 1 ≤ Cflow ∧
    ∀ {T freq a P₀ ε η Rmean Rcorr d D ν Cinv κ₀ Qmax Csolver εsolver G Y γ Cq Dq : ℝ}
      {q bLin b Nmin : ℕ} (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (hR : 1 ≤ Rcorr)
      (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b),
      a ≤ (3:ℝ)/2 → T ≤ Rcorr → 1 ≤ G → Real.log freq ≤ G →
      0 < d → d ≤ D → 0 ≤ ν → ν < 1 →
      PreparedPacketExactAtRadius (T := T) (freq := freq) (a := a) (P₀ := P₀)
        (ε := ε) (η := η) (Rmean := Rmean) (Rcorr := Rcorr) (d := d) (D := D) (ν := ν)
        (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax) (Csolver := Csolver) (εsolver := εsolver)
        G Y dLow Bphys γ Cq Dq hT hf ha hR q bLin b Nmin hLin hb →
      PreparedPacketExactWithFlowClassAtRadius (T := T) (freq := freq) (a := a) (P₀ := P₀)
        (ε := ε) (η := η) (Rmean := Rmean) (Rcorr := Rcorr) (d := d) (D := D) (ν := ν)
        (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax) (Csolver := Csolver) (εsolver := εsolver)
        G Y dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b Nmin hLin hb := by
  obtain ⟨Cflow,hCflow,read⟩ := exists_manuscriptExactFlow_physicalClasses_of_packet_accuracy hLow hPhys
  refine ⟨Cflow,hCflow,?_⟩
  intro T freq a P₀ ε η Rmean Rcorr d D ν Cinv κ₀ Qmax Csolver εsolver G Y γ Cq Dq
    q bLin b Nmin hT hf ha hR hLin hb ha' hTR hG hLog hd hD hν hν₁ build
  unfold PreparedPacketExactAtRadius at build
  unfold PreparedPacketExactWithFlowClassAtRadius
  intros N hN Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ Peak e Yq Jcap W
    remainder Kparent Klead Jl J₂ l I S Si Ω old X V Q Z J A₀ Ader toCov Dφ Ctime wt Sc Rc HC L
    Cmass Cmom Bword Bflow hProfile hEquations hArrays hStateData hFlowData hQuarterData hCurvatureData hPhysicalData
    p baseTrace lower readout Aop Bop
  have result := @build N hN Φ normal ampDir v₀ c₀ φ K amp f P ψ C B Hparent Hψ
    Peak e Yq Jcap W remainder Kparent Klead Jl J₂ l
    hProfile hEquations hArrays hStateData hFlowData hQuarterData hCurvatureData hPhysicalData
  obtain ⟨base,v,c,hv,hc,hAgree,hPc,hPv,hRep,hRef,hCarleman,
    z,u,U,ζ,hSol,hInit,hParity,hRange,hSix,hGap,hHistory,hGate,hNorm,hAccuracy,hConstraint,hActual,hSmooth,
    hTime,hDifference,hJet,hWeak,hSob,hPoint,cNew,vNew,Bg,g,Φnew,hcNew,hvNew,hvS,hPcNew,⟨PvNew⟩,
    hFields,hX,hY,hInitNew,hFlow,hJac,hFaces,hXj,hYj⟩ := result
  have hDq : Dq ≤ (N:ℝ) := by
    have hq : (0:ℝ) ≤ (q:ℝ) := Nat.cast_nonneg q
    linarith only [hGap,hq]
  have hb₄ : 4 ≤ b := by omega
  have hBase : carlemanOrderNorm G freq lower base ≤ ENNReal.ofReal (Real.exp (2*G)) :=
    le_self_add.trans hCarleman
  have classes : ExactPacketWeightedFlowClass a Rcorr G Cflow Φnew vNew u := by
    unfold ExactPacketWeightedFlowClass
    exact @read T freq a Rcorr G d D ν Cinv κ₀ Qmax εsolver Csolver hT hf
      (zero_le_one.trans ha.le) ha' hR hTR hG hLog hd hD hν hν₁ bLin b hb₄
      cNew vNew Bg g Φnew base z u hcNew hvNew hvS PvNew hSmooth hFields hActual hBase N Dq hDq hAccuracy
      hFlow hInitNew hJac hFaces hYj
  exact ⟨base,v,c,hv,hc,hAgree,hPc,hPv,hRep,hRef,hCarleman,
    z,u,U,ζ,hSol,hInit,hParity,hRange,hSix,hGap,hHistory,hGate,hNorm,hAccuracy,hConstraint,hActual,hSmooth,
    hTime,hDifference,hJet,hWeak,hSob,hPoint,cNew,vNew,Bg,g,Φnew,hcNew,hvNew,hvS,hPcNew,⟨PvNew⟩,
    hFields,hX,hY,hInitNew,hFlow,hJac,hFaces,hXj,hYj,classes⟩

end ChaplyginBlowup.Acoustic
