import ChaplyginBlowup.SoundProfileTransverseStageFromPreceding
import ChaplyginBlowup.SoundProfileClosedUpdateFromStageWords
import ChaplyginBlowup.SoundProfileTimeGradeCylinderAlignment
import ChaplyginBlowup.ProfileGeometryTotalJetReadout
import ChaplyginBlowup.SoundProfileTimeGradeBudget
import ChaplyginBlowup.SoundProfileTransverseArrayBudget

/-! Once the actual mean is chosen, solve for the transverse profile and
use that very solution in the next acoustic profile and cancellation. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 68000000 in
theorem exists_actual_transverseAcousticProfileStep_with_cost_and_reflection :
    ∃ Cg Cm Cs CtransportShift Cforce Ca : ℝ,
      0 < Cg ∧ 0 < Cm ∧ 0 < Cs ∧ 0 < CtransportShift ∧ 0 < Cforce ∧ 0 < Ca ∧
    ∀ {T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop : ℝ}
      (hT : 0 < T) (s : Icc (0:ℝ) T) (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ w) (_ : 0 < Rw)
      (_ : 0 ≤ d) (_ : 0 ≤ a) (_ : 1 ≤ r) (_ : 0 ≤ H) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Peak) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
      (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2) (N : ℕ) (_ : 0 < N) {n : ℕ} (_ : 2 ≤ n)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
      (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ)
      (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
      (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ) (f fθ : SpaceTime × ℝ → ℝ) (Cz : ℕ → ℝ),
      let p := 2*Real.pi
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      let interior := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let Ω := slab ×ˢ (univ : Set ℝ)
      let D := O ×ˢ (univ : Set ℝ)
      let direction := transverseLabelAngleAxis
      let R₀ := fixedTransverseFrame m₀ hm₀
      let e := chaplyginEnthalpy (fun z => (c z)⁻¹)
      let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
      let old (z : SpaceTime) : SoundState := (v z,c z)
      let V (j : ℕ) (z : SpaceTime × ℝ) := M j z.1+U j z
      let V₀ := Function.update V n (U n)
      let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(U n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let rem (z : SpaceTime × ℝ) := profileLinearized old (V n) z+profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(V n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let Kf := 1+H
      let q := N-1
      let r₂ := 2*r
      let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
      ClosedSlabFlowRegularity T X v →
      ContDiffOn ℝ ∞ X slab → ContDiffOn ℝ ∞ Y slab → ContDiffOn ℝ ∞ v slab →
      ContDiffOn ℝ ∞ c slab → ContDiffOn ℝ ∞ b slab → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ σ Ω →
      (∀ (t : I) y, Y (t,X (t,y)) = y ∧ X (t,Y (t,y)) = y) →
      (∀ y ∈ O, ∀ (t : I), b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
      (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c z)⁻¹) v (t,x) = 0) →
      (∀ y ∈ O, ∀ (t : I), t ≤ s → ‖velocityJacobian v (flowLift X (t,y))‖ ≤ Lv) →
      (∀ y ∈ O, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
      (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) slab ∧ ContDiffOn ℝ ∞ (U i) Ω ∧
        ∀ z ∈ slab, Function.Periodic (fun β => U i (z,β)) p) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) y, y ∉ K → ∀ β, U i ((t,X (t,y)),β) = 0) →
      (∀ z ∈ slab, averageOf p (fun β => U n (z,β)) = 0) → (U n = fun z => (ell z • b z.1,σ z)) →
      (∀ z ∈ interior, soundJetResidual (old z) (fderiv ℝ (M n) z)+soundSpaceOperator (M n z) (fderiv ℝ old z) =
        -averageOf p (fun β => F₀ (z,β))) →
      (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
      (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
        (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
        (∀ x (t : I), Q₁ x t = (velocityJacobian v (flowLift X (t,x))).comp (Q x t)) →
        ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
          (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
          ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
      (∀ t, α*g t ≤ Peak) → (∀ z ∈ slab, b z ≠ 0) →
      (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
      (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
      ProfileTotalJetBound T v q 0 a r Hv → ProfileTotalJetBound T b N 0 a r Hb →
      ProfileTotalJetBound T c N 0 a r Hc → ProfileTotalJetBound T inv q 0 a r Hi →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ N → ∀ m x,
        ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x m‖ ≤
          Hm i j*weight (m+j) a r₂) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ N+(if i=n then 1 else 0) → ∀ m,
        let u := profileSlabTimeWordJet direction (α*g t)⁻¹ (profileSoundFibre (U i)) j t m
        MemLp u 2 (profileCylinderMeasure w Rw) ∧ lpNorm u 2 (profileCylinderMeasure w Rw) ≤ Hu i j*weight (m+j) a r₂ ∧
        MemLp u ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm u ∞ (profileCylinderMeasure 0 Rw) ≤ Hu i j*weight (m+j) a r₂) →
      (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
      (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
      (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j a ρpos) →
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
      (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ d*weight k a r) →
      let Kjet (k : ℕ) := H*profileTimeFactor L k
      ProfileTotalJetBound T (velocityJacobian X) N 0 a r Kjet →
      ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 a r Kjet →
      ProfileTotalJetBound T (v ∘ flowLift X) N 0 a r Kjet →
      let Hd (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
      let He (k : ℕ) := ∑ j ∈ range (k+1), 3*Hd j*Hu n (k-j)
      let CV (i j : ℕ) := Hm i j+Peak*Hu i j
      let Ks (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hb (j-i))
      let Sskew (k : ℕ) := ∑ j ∈ range (k+1), 3*Ks j*He (k-j)
      let Sp (k : ℕ) := ∑ j ∈ range (k+1), 3*Hc j*Hu n (k-j)
      let slow (k : ℕ) (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), CV ij.2 j*Hu ij.1 (k-j)) +
         18*(∑ j ∈ range (k+1), Hm ij.1 j*Hu ij.2 (k-j))
      let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(A*Hb l)*CV i (j-l)
      let angular (k : ℕ) (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase A i j*Hu l (k-j)
      let So (k : ℕ) := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij) +
        (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) + angular k 1 n 1
      let out (C : ℕ → ℝ) := ∑ k ∈ range (q+1),
        C k*r₂^(k+1)*Real.exp (Cs*(1+a)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15)
      let Ctransport := ∑ j ∈ range (q+1), Hv j*r₂^j*Real.exp (CtransportShift*(1+a)*(1+(j:ℝ))^16*(θ⁻¹)^15)
      let A₀ := a+θ*(1+a)
      let AforceAt : ℕ → ℝ := Nat.rec A₀ (fun _ a => a+θ*(1+a))
      let rForceAt : ℕ → ℝ := Nat.rec r₂ (fun _ s => 8*s)
      let forceCost (j : ℕ) := 4*rForceAt j*Real.exp (Cforce*(1+AforceAt j)*2^16*(θ⁻¹)^15)
      let HforceAt : ℕ → ℝ := Nat.rec (out Sskew+out Sp+2*out So)
        (fun j h => h*(1+(2:ℝ)^q*(3*Ctransport*forceCost j)))
      let rf := ∑ j ∈ range (q+1), 2*(ρpos*((Dpos+1)*(4*rForceAt j)+2)*Real.exp (AforceAt j))
      let H₂ := ((1+Δinv/Rw)^(2*w)*Jinv)^(1/(2:ℝ≥0∞)).toReal * ∑ j ∈ range (q+1), HforceAt j
      let H₀ := ∑ j ∈ range (q+1), HforceAt j
      let Aforce := AforceAt q
      let Hq := ‖R₀.toContinuousLinearMap‖*H
      let rGram := 2*r*(1+3*Kf^2*Hq^2)
      let Ci := 2*Kf^2
      let Lp := max L (1+9*Ci*(6*Hq^2*((N:ℝ)+1)))
      let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
      let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
      let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
      let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
      let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
      let ρ := 2*max r rGram
      let cost (C : ℕ → ℝ) (o : ℕ) := ∑ j ∈ range (N+1),
        C j*ρ^(j+o)*Real.exp (Cg*(1+a)*(1+(↑(j+o):ℝ))^16*(θ⁻¹)^15)
      let Cq := cost (fun k => Hq*profileTimeFactor L k) 0
      let Cq₁ := cost (fun k => Hq*profileTimeFactor L k) 1
      let Cp := cost Pcap 0
      let Cb := cost Bcap 1
      let Cv := cost Acap 0
      let A := max (a+θ*(1+a)) Aforce
      let rUse := max r ρ
      let coercivity := (1-Kh*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*Lv)^2)
      let Amax := 2*Kf*(Hq*weight 1 a r)
      let Kbase := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Hq^2/coercivity))
      let D₀ := 1+Kbase*(Real.sqrt s*Amax)
      let K₀ := (1+Jprop)*max (max 1 D₀) (2*(Kbase*Real.sqrt s+(T-(s:ℝ))))
      let CP := 6*Kf^2*Cq
      let radius := 2*max (max (16*rUse*(1+3*Kf^2*Cq^2)) rf) 0*(1+K₀*(6*CP*Cq₁))
      let Hhom := 2*K₀*(6*CP*(H₂+H₀))
      let sMix := max rUse (max rf radius)
      let Fb := (2:ℝ)^N*(3*Cp*(H₂+H₀))
      let HW := (Fb+Hhom)*(1+3*Cb*(2:ℝ)^N)^N
      let A' : ℕ → ℝ := Nat.rec A (fun _ a => a+θ*(1+a))
      let R' : ℕ → ℝ := Nat.rec sMix (fun _ r => 8*r)
      let loss (j : ℕ) := 4*R' j*Real.exp (Cm*(1+A' j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*Cq*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*Cv*loss j)))
      let Rout (j : ℕ) := 2*(rUse*((d+1)*(4*R' j)+2)*Real.exp (A' j))
      let mul₂ := ((1+Δ/Rw)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal
      let transverseBudget := closedTransverseProfileArrayBudget Cg Cm Cs CtransportShift Cforce T (s:ℝ) w Rw Δ Jdet d a r H L θ
        ρpos Dpos Δinv Jinv Peak Kh Lv Jprop ‖R₀.toContinuousLinearMap‖ N n Hv Hb Hc Hi Hm Hu
      let Dκ := transverseBudget.1
      let Aκ := transverseBudget.2.1
      let rκ := transverseBudget.2.2
      ∀ {Ntot : ℕ}, n < Ntot → ∀ {dSound : ℝ}, 0 < dSound →
      (∀ t : I, ∀ y ∈ K, dSound ≤ |c (t,X (t,y))|) →
      ContDiffOn ℝ ∞ φ slab →
      EqOn b (spatialGradient φ) interior → EqOn (materialDerivative v φ) 0 interior →
      (∀ z ∈ interior, ⟪b z,a₁ z⟫ = 0) →
      (∀ w ∈ interior ×ˢ univ, V₀ 1 w = (f w • a₁ w.1,0)) →
      (∀ w ∈ interior ×ˢ univ, profileAngleDerivative (V₀ 1) w = (fθ w • a₁ w.1,0)) →
      (∀ j < n, EqOn (soundProfileCoefficient Ntot j old φ V₀) 0 (interior ×ˢ univ)) →
      (∀ j, 0 ≤ Cz j) →
      ProfileTotalJetBound T (soundFibreEquiv ∘ old) N 0 a r Cz →
      let Aup := max a Aκ
      let rUp := max r₂ rκ
      let Ccap := ∑ j ∈ range (N+1), Hc j
      let Bcap' := ∑ j ∈ range (N+1), Hb j
      let Lsrc := closedAcousticInputUniformWordCap n N Cz Hb CV Hm Hu (Hu n) (fun _ => Dκ)
      let budget := closedLongitudinalStepArrayBudget Ca Aup rUp θ H dSound Ccap Bcap' Lsrc Lsrc m₀
      ∃ (R : SoundProfile) (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space)
        (R' : SoundProfile) (DP AP rP : ℝ),
        let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
        let Vnext := Function.update (Function.update V₀ n (fun z => V n z+(κ z,0))) (n+1) P
        0 ≤ Dκ ∧ 0 ≤ Aκ ∧ 1 ≤ rκ ∧ 0 ≤ DP ∧ 0 ≤ AP ∧ 1 ≤ rP ∧
        DP = budget.1 ∧ rP = budget.2 ∧ AP = Aup+θ*(1+Aup) ∧
        ((2*((N:ℝ)+1))*θ ≤ 1 → 1+Aκ ≤ ((N:ℝ)+1)*((1+a)*Real.exp 1)) ∧
        ContDiffOn ℝ ∞ R Ω ∧ EqOn R rem (interior ×ˢ univ) ∧ ContDiffOn ℝ ∞ κ Ω ∧
        (∀ x ∈ D, (0 < (s:ℝ) → totalTimeIntegral s.property.1
          (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) ∧
        (∀ x ∈ D, ∀ t : I, κ ((t,X (t,x.1)),x.2) = velocityJacobian X (t,x.1) (R₀ (W x t))) ∧
        (∀ z ∈ slab, Function.Periodic (fun β => κ (z,β)) p ∧ averageOf p (fun β => κ (z,β)) = 0) ∧
        (∀ z ∈ Ω, ⟪b z.1,κ z⟫ = 0) ∧ (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
          materialDerivative v (fun x => κ (x,β)) z =
            amplitudeRhs (velocityJacobian v z) (b z) (κ (z,β))-phaseTransverse (b z) (R (z,β)).fst) ∧
        ((∀ (t : I) y, X (t,-y) = -X (t,y)) →
          (∀ (t : I) x, v (t,-x) = -v (t,x)) →
          (∀ z ∈ slab, b (soundSpaceReflect z) = b z) → (∀ y ∈ K, -y ∈ K) →
          (∀ z ∈ Ω, R (soundProfileInputReflect z) = soundStateReflect (R z)) →
          ∀ z ∈ Ω, κ (soundProfileInputReflect z) = -κ z) ∧
        ContDiffOn ℝ ∞ R' Ω ∧ EqOn R' (fun z => R z+closedProfileSlowLinearization T old (fun u => (κ u,0)) z) Ω ∧
        ContDiffOn ℝ ∞ P Ω ∧ (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
        (∀ z ∈ slab, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
          ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • b z) ∧
            (-c z) • soundExchange (b z) (deriv (fun η => P (z,η)) β)+R' (z,β) = 0) ∧
        (∀ j ≤ n, EqOn (soundProfileCoefficient Ntot j old φ Vnext) 0 (interior ×ˢ univ)) ∧
        ∀ (t : I) j, j ≤ N → ∀ m,
          let Jκ := profileSlabTimeWordJet direction (α*g t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
          let JP := profileSlabTimeWordJet direction (α*g t)⁻¹ (profileSoundFibre P) j t m
          MemLp Jκ 2 (profileCylinderMeasure w Rw) ∧ lpNorm Jκ 2 (profileCylinderMeasure w Rw) ≤ Dκ*weight (m+j) Aκ rκ ∧
          MemLp Jκ ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm Jκ ∞ (profileCylinderMeasure 0 Rw) ≤ Dκ*weight (m+j) Aκ rκ ∧
          MemLp JP 2 (profileCylinderMeasure w Rw) ∧ lpNorm JP 2 (profileCylinderMeasure w Rw) ≤ DP*weight (m+j) AP rP ∧
          MemLp JP ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm JP ∞ (profileCylinderMeasure 0 Rw) ≤ DP*weight (m+j) AP rP := by
  obtain ⟨Cg,Cm,Cs,Cv,Cp,hCg,hCm,hCs,hCv,hCp,hKStage⟩ := exists_closedProfileTransverseStage_of_precedingProfiles_with_reflection
  obtain ⟨Ca,hCa,hPStage⟩ := exists_quantitative_closedProfileUpdate_with_cost_of_stageWords
  refine ⟨Cg,Cm,Cs,Cv,Cp,Ca,hCg,hCm,hCs,hCv,hCp,hCa,?_⟩
  intro T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁
    hρ hDp hPeak hKh hLv hJprop hGap N hN n hn O K hO hK hBall hCover X Y v b c m₀ hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu
    a₁ φ f fθ Cz p I slab interior Ω D direction R₀ e grad old V V₀ F₀ rem Kf q r₂ inv
    hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
    hAmp hNz hCoeffPos hProfPos hvJ hbJ hcJ hiJ hMWords hUWords hDispInv hDetInv hXJet
    hDisp hDet hYJet Kjet hDX hDY hVY
    Hd He CV Ks Sskew Sp slow phase angular So out Ctransport A₀ AforceAt rForceAt forceCost HforceAt rf H₂ H₀ Aforce
    Hq rGram Ci Lp Qcap Icap Pcap Bcap Acap ρ cost Cq Cq₁ Cp' Cb Cv' A rUse coercivity Amax Kbase D₀ K₀ CP radius Hb'
    sMix Fb HW A' R' loss HJ Rout mul₂ transverseBudget Dκ Aκ rκ Ntot hNtot dSound hdSound hSpeed hφ hGrad hTransport hOrth hFirst
    hFirstθ hCancel hCz hzJ Aup rUp Ccap Bcap' Lsrc budget
  have hq : q ≤ N := Nat.sub_le _ _
  have hUlo (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) :=
    hUWords i hi t j (hj.trans (Nat.le_add_right _ _)) m
  obtain ⟨R,W,κ,hR,hREq,hROff,hκ,hWindow,hFrame,hκAng,hκOrth,hκOff,hκRate,hReflect,hκRaw⟩ :=
    hKStage hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁ hρ hDp hPeak hKh hLv hJprop hGap
      N hN hn hO hK hBall hCover X Y v b c hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu
      hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
      hAmp hNz hCoeffPos hProfPos hvJ
      (fun t j hj => hbJ t j (hj.trans hq)) (fun t j hj => hcJ t j (hj.trans hq)) hiJ
      (fun i hi t j hj => hMWords i hi t j (hj.trans hq))
      (fun i hi t j hj => hUlo i hi t j (hj.trans hq))
      hDispInv hDetInv hXJet hDisp hDet hYJet hDX hDY hVY
  have hA' (j : ℕ) : 0 ≤ A' j := by
    induction j with
    | zero => exact (show 0 ≤ a+θ*(1+a) by positivity).trans (le_max_left _ _)
    | succ j ih =>
      change 0 ≤ A' j+θ*(1+A' j)
      positivity
  have hrUse : 1 ≤ rUse := hr.trans (le_max_left _ _)
  have hr' (j : ℕ) : 0 ≤ R' j := by
    induction j with
    | zero => exact (zero_le_one.trans hrUse).trans (le_max_left _ _)
    | succ j ih =>
      change 0 ≤ 8*R' j
      positivity
  have hRout (j : ℕ) : 0 ≤ Rout j := by
    have := hr' j
    have := zero_le_one.trans hrUse
    dsimp only [Rout]
    positivity
  obtain ⟨hDκ,hAκ,hrκ,hκEst⟩ := profileCylinder_uniformTimeGradeWords (w := w) (R := Rw) hT.le
    (fun z => κ ((z.1,z.2.1),z.2.2)) N (fun t => (α*g t)⁻¹) (fun j => mul₂*HJ j) HJ A' Rout
    (fun j _ => hA' j) (fun j _ => hRout j) hκRaw
  let Aout := Aup+θ*(1+Aup)
  have haUp := ha.trans (le_max_left a Aκ)
  have hAup : 0 ≤ Aup := haUp
  have hr₂ : 1 ≤ r₂ := by dsimp only [r₂]; linarith only [hr]
  have hrUp : 1 ≤ rUp := hrκ.trans (le_max_right _ _)
  have hrUp₀ := zero_le_one.trans hrUp
  have hAup' : Aup ≤ Aout := le_add_of_nonneg_right (by positivity)
  have hParam {A₁ A₂ r₁ r₂' : ℝ} (hA : A₁ ≤ A₂) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂') (m : ℕ) :
      weight m A₁ r₁ ≤ weight m A₂ r₂' := by
    have hr₂' := hr₁.trans hr
    unfold weight
    gcongr
  have hPay (m : ℕ) : weight m a r₂ ≤ weight m Aup rUp :=
    hParam (le_max_left _ _) (zero_le_one.trans hr₂) (le_max_left _ _) m
  have hrRaw : r ≤ rUp := (show r ≤ r₂ by dsimp only [r₂]; linarith only [hr]).trans (le_max_left _ _)
  have hPay' (m : ℕ) : weight m a r ≤ weight m Aout rUp :=
    hParam ((le_max_left a Aκ).trans hAup') (zero_le_one.trans hr) hrRaw m
  have hCcap : 0 ≤ Ccap := sum_nonneg fun j _ => (hCoeffPos j).2.2.1
  have hBcap' : 0 ≤ Bcap' := sum_nonneg fun j _ => (hCoeffPos j).2.1
  have hk (j : ℕ) : 0 ≤ Kjet j := mul_nonneg hH (profileTimeFactor_nonneg hL j)
  have hK₀ : Kjet 0 ≤ H := by simp [Kjet,profileTimeFactor]
  have hXJ : ProfileTotalJetBound T (velocityJacobian X) N 0 Aout rUp Kjet := by
    intro t j hj x m
    exact (hDX t j hj x m).trans (mul_le_mul_of_nonneg_left (hPay' (m+j+0)) (hk j))
  have hCJ : ProfileTotalJetBound T c N 0 Aout rUp (fun _ => Ccap) := by
    intro t j hj x m
    have hCj : Hc j ≤ Ccap := single_le_sum (f := Hc) (fun i _ => (hCoeffPos i).2.2.1)
      (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (hcJ t j hj x m).trans (mul_le_mul hCj (hPay' (m+j+0)) (by unfold weight; positivity) hCcap)
  have hBJ : ProfileTotalJetBound T b N 0 Aout rUp (fun _ => Bcap') := by
    intro t j hj x m
    have hBj : Hb j ≤ Bcap' := single_le_sum (f := Hb) (fun i _ => (hCoeffPos i).2.1)
      (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (hbJ t j hj x m).trans (mul_le_mul hBj (hPay' (m+j+0)) (by unfold weight; positivity) hBcap')
  have hZWords (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) (x : Space × ℝ) :
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (old ∘ Prod.fst)) j t) x m‖ ≤
        Cz j*weight (m+j) Aup rUp := by
    have hSmooth := soundFibreEquiv.contDiff.comp_contDiffOn (hv.prodMk hc)
    have h := hzJ.labelAngleLift hT (zero_le_one.trans hr) hCz hSmooth t j hj x m
    change ‖orderedWordJet transverseLabelAngleAxis
      (fun y : Space × ℝ => iteratedDerivWithin j (fun s => soundFibreEquiv (v (s,y.1),c (s,y.1))) I t) x m‖ ≤ _
    rw [Nat.add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hPay (m+j)) (hCz j))
  have hbWords (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) (x : Space × ℝ) :
      ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection b) j t) x m‖ ≤
        Hb j*weight (m+j) Aup rUp := by
    have h := hbJ.labelAngleLift hT (zero_le_one.trans hr) (fun j => (hCoeffPos j).2.1) hb t j hj x m
    change ‖orderedWordJet transverseLabelAngleAxis
      (fun y : Space × ℝ => iteratedDerivWithin j (fun s => b (s,y.1)) I t) x m‖ ≤ _
    rw [Nat.add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hPay (m+j)) (hCoeffPos j).2.1)
  let amp (t : I) := α*g t
  have hamp (t : I) : 0 < amp t := mul_pos hα (hg t)
  let Jo (U : SoundProfile) (t : I) (j m : ℕ) :=
    profileSlabTimeWordJet direction (amp t)⁻¹ (profileSoundFibre U) j t m
  let Du (j : ℕ) := Dκ
  have hκUp (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) :
      let Jκ := profileSlabTimeWordJet direction (amp t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
      MemLp Jκ 2 (profileCylinderMeasure w Rw) ∧ lpNorm Jκ 2 (profileCylinderMeasure w Rw) ≤ Dκ*weight (m+j) Aup rUp ∧
      MemLp Jκ ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm Jκ ∞ (profileCylinderMeasure 0 Rw) ≤ Dκ*weight (m+j) Aup rUp := by
    have h := hκEst t j hj m
    have he : Dκ*weight (m+j) Aκ rκ ≤ Dκ*weight (m+j) Aup rUp :=
      mul_le_mul_of_nonneg_left
        (hParam (le_max_right a Aκ) (zero_le_one.trans hrκ) (le_max_right r₂ rκ) (m+j)) hDκ
    exact ⟨h.1,h.2.1.trans he,h.2.2.1,h.2.2.2.trans he⟩
  have hMeanUp (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) (x : Space × ℝ) :
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x m‖ ≤
        Hm i j*weight (m+j) Aup rUp :=
    (hMWords i hi t j hj m x).trans (mul_le_mul_of_nonneg_left (hPay (m+j)) (hProfPos i j).1)
  have hOscUp (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (t : I) (j : ℕ)
      (hj : j ≤ N+(if i=n then 1 else 0)) (m : ℕ) :
      MemLp (Jo (U i) t j m) 2 (profileCylinderMeasure w Rw) ∧
      lpNorm (Jo (U i) t j m) 2 (profileCylinderMeasure w Rw) ≤ Hu i j*weight (m+j) Aup rUp ∧
      MemLp (Jo (U i) t j m) ∞ (profileCylinderMeasure 0 Rw) ∧
      lpNorm (Jo (U i) t j m) ∞ (profileCylinderMeasure 0 Rw) ≤ Hu i j*weight (m+j) Aup rUp := by
    have h := hUWords i hi t j hj m
    have he := mul_le_mul_of_nonneg_left (hPay (m+j)) (hProfPos i j).2
    exact ⟨h.1,h.2.1.trans he,h.2.2.1,h.2.2.2.trans he⟩
  have hiN {i : ℕ} (hi : i ∈ Finset.Icc 1 (n-1)) : i ∈ Finset.Icc 1 n := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hl,hr.trans (Nat.sub_le _ _)⟩
  have hjN {i j : ℕ} (hj : j ≤ N) : j ≤ N+(if i=n then 1 else 0) := hj.trans (Nat.le_add_right _ _)
  have hFull (i : ℕ) (hi : i ∈ Finset.Icc 1 (n-1)) (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) (x : Space × ℝ) :
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x m‖ ≤
        CV i j*weight (m+j) Aup rUp := by
    have h := hFamily i (hiN hi)
    have hO := hOscUp i (hiN hi) t j (hjN hj) m
    exact profile_completed_mixedPointwise_le_of_split (R := Rw) hT (M i) (U i) t j m (amp t) (hamp t) (hAmp t)
      (hProfPos i j).2 hrUp₀ h.1 h.2.1 h.2.2
      (fun y => by simpa only [profileSlabTimeWordJet,one_smul] using hMeanUp i (hiN hi) t j hj m y) hO.2.2.1 hO.2.2.2 x
  have hKcompact : IsCompact K := (isCompact_closedBall (0:Space) (ℓ/2)).of_isClosed_subset hK hBall
  have hNonzero (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∈ K) :
      c (t,X (t,y)) ≠ 0 ∧ b (t,X (t,y)) ≠ 0 := by
    refine ⟨?_,hNz _ ⟨ht,mem_univ _⟩⟩
    intro he
    have hh := hSpeed ⟨t,ht⟩ y hy
    change dSound ≤ |c (t,X (t,y))| at hh
    rw [he,abs_zero] at hh
    exact hdSound.not_ge hh
  obtain ⟨Rnew,DP,rP,hDcost,hrCost,hDP,hrP,hRnew,hRnewEq,hP,hPOff,hPAng,hCoeff,hPWords⟩ :=
    hPStage (w := w) (Rw := Rw) (N := Ntot) (q := N) hT hn hNtot hAup hrUp hθ hθ₁ hH hdSound hCcap hBcap'
      hKcompact v b X Y c φ hm₀ hFlow Kjet hK₀ M U R κ a₁ f fθ amp Cz Hb CV Hm Hu Hu (Hu n) (Hu n) Du Du
      hv hc hb hφ hX.continuousOn hY.continuousOn hR hκ (fun t ht x => hInv ⟨t,ht⟩ x) hNonzero hFamily
      (fun i hi t ht y hy β => hUoff i hi ⟨t,ht⟩ y hy β) hUMean hMeanEq
      (fun z hz => by simpa only [add_assoc] using hREq hz) hκAng hκOrth
      (fun t ht y hy β => hκOff ⟨t,ht⟩ y hy β) hκRate hGrad hTransport hOrth hFirst hFirstθ hCancel
      hamp hXJ hCJ hBJ (fun t y hy => hPhase y (hCover (hBall hy)) t) hSpeed
      (fun j _ => ⟨hCz j,(hCoeffPos j).2.1,(hProfPos n j).2,(hProfPos n j).2,hDκ,hDκ⟩)
      (fun i hi j _ => ⟨by dsimp only [CV]; have := (hProfPos i j).1; have := (hProfPos i j).2; positivity,
        (hProfPos i j).1,(hProfPos i j).2,(hProfPos i j).2⟩)
      hZWords hbWords hFull (fun i hi => hMeanUp i (hiN hi))
      (fun i hi t j hj m => hOscUp i (hiN hi) t j (hjN hj) m)
      (fun t j hj m => hOscUp n (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩) t j (by simpa only [if_true] using hj) m)
      hκUp
  have hAout : 0 ≤ Aout := hAup.trans hAup'
  refine ⟨R,W,κ,Rnew,DP,Aout,rP,hDκ,hAκ,hrκ,hDP,hAout,hrP,hDcost,hrCost,rfl,?_,
    hR,hREq,hκ,hWindow,hFrame,hκAng,hκOrth,hκOff,hκRate,hReflect,hRnew,hRnewEq,hP,hPOff,hPAng,hCoeff,?_⟩
  · intro hStep
    exact transverseProfileExponentSum_le ha hθ.le hq hStep
  · intro t j hj m
    exact ⟨(hκEst t j hj m).1,(hκEst t j hj m).2.1,(hκEst t j hj m).2.2.1,(hκEst t j hj m).2.2.2,hPWords t j hj m⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 68000000 in
theorem exists_actual_transverseAcousticProfileStep_with_reflection :
    ∃ Cg Cm Cs Cv Cp Ca : ℝ, 0 < Cg ∧ 0 < Cm ∧ 0 < Cs ∧ 0 < Cv ∧ 0 < Cp ∧ 0 < Ca ∧
    ∀ {T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop : ℝ}
      (hT : 0 < T) (s : Icc (0:ℝ) T) (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ w) (_ : 0 < Rw)
      (_ : 0 ≤ d) (_ : 0 ≤ a) (_ : 1 ≤ r) (_ : 0 ≤ H) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Peak) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
      (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2) (N : ℕ) (_ : 0 < N) {n : ℕ} (_ : 2 ≤ n)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
      (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ)
      (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
      (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ) (f fθ : SpaceTime × ℝ → ℝ) (Cz : ℕ → ℝ),
      let p := 2*Real.pi
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      let interior := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let Ω := slab ×ˢ (univ : Set ℝ)
      let D := O ×ˢ (univ : Set ℝ)
      let direction := transverseLabelAngleAxis
      let R₀ := fixedTransverseFrame m₀ hm₀
      let e := chaplyginEnthalpy (fun z => (c z)⁻¹)
      let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
      let old (z : SpaceTime) : SoundState := (v z,c z)
      let V (j : ℕ) (z : SpaceTime × ℝ) := M j z.1+U j z
      let V₀ := Function.update V n (U n)
      let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(U n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let rem (z : SpaceTime × ℝ) := profileLinearized old (V n) z+profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(V n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let Kf := 1+H
      let q := N-1
      let r₂ := 2*r
      let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
      ClosedSlabFlowRegularity T X v →
      ContDiffOn ℝ ∞ X slab → ContDiffOn ℝ ∞ Y slab → ContDiffOn ℝ ∞ v slab →
      ContDiffOn ℝ ∞ c slab → ContDiffOn ℝ ∞ b slab → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ σ Ω →
      (∀ (t : I) y, Y (t,X (t,y)) = y ∧ X (t,Y (t,y)) = y) →
      (∀ y ∈ O, ∀ (t : I), b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
      (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c z)⁻¹) v (t,x) = 0) →
      (∀ y ∈ O, ∀ (t : I), t ≤ s → ‖velocityJacobian v (flowLift X (t,y))‖ ≤ Lv) →
      (∀ y ∈ O, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
      (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) slab ∧ ContDiffOn ℝ ∞ (U i) Ω ∧
        ∀ z ∈ slab, Function.Periodic (fun β => U i (z,β)) p) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) y, y ∉ K → ∀ β, U i ((t,X (t,y)),β) = 0) →
      (∀ z ∈ slab, averageOf p (fun β => U n (z,β)) = 0) → (U n = fun z => (ell z • b z.1,σ z)) →
      (∀ z ∈ interior, soundJetResidual (old z) (fderiv ℝ (M n) z)+soundSpaceOperator (M n z) (fderiv ℝ old z) =
        -averageOf p (fun β => F₀ (z,β))) →
      (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
      (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
        (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
        (∀ x (t : I), Q₁ x t = (velocityJacobian v (flowLift X (t,x))).comp (Q x t)) →
        ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
          (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
          ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
      (∀ t, α*g t ≤ Peak) → (∀ z ∈ slab, b z ≠ 0) →
      (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
      (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
      ProfileTotalJetBound T v q 0 a r Hv → ProfileTotalJetBound T b N 0 a r Hb →
      ProfileTotalJetBound T c N 0 a r Hc → ProfileTotalJetBound T inv q 0 a r Hi →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ N → ∀ m x,
        ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x m‖ ≤
          Hm i j*weight (m+j) a r₂) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ N+(if i=n then 1 else 0) → ∀ m,
        let u := profileSlabTimeWordJet direction (α*g t)⁻¹ (profileSoundFibre (U i)) j t m
        MemLp u 2 (profileCylinderMeasure w Rw) ∧ lpNorm u 2 (profileCylinderMeasure w Rw) ≤ Hu i j*weight (m+j) a r₂ ∧
        MemLp u ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm u ∞ (profileCylinderMeasure 0 Rw) ≤ Hu i j*weight (m+j) a r₂) →
      (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
      (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
      (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j a ρpos) →
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
      (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ d*weight k a r) →
      let Kjet (k : ℕ) := H*profileTimeFactor L k
      ProfileTotalJetBound T (velocityJacobian X) N 0 a r Kjet →
      ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 a r Kjet →
      ProfileTotalJetBound T (v ∘ flowLift X) N 0 a r Kjet →
      let Hd (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
      let He (k : ℕ) := ∑ j ∈ range (k+1), 3*Hd j*Hu n (k-j)
      let CV (i j : ℕ) := Hm i j+Peak*Hu i j
      let Ks (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hb (j-i))
      let Sskew (k : ℕ) := ∑ j ∈ range (k+1), 3*Ks j*He (k-j)
      let Sp (k : ℕ) := ∑ j ∈ range (k+1), 3*Hc j*Hu n (k-j)
      let slow (k : ℕ) (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), CV ij.2 j*Hu ij.1 (k-j)) +
         18*(∑ j ∈ range (k+1), Hm ij.1 j*Hu ij.2 (k-j))
      let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(A*Hb l)*CV i (j-l)
      let angular (k : ℕ) (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase A i j*Hu l (k-j)
      let So (k : ℕ) := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij) +
        (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) + angular k 1 n 1
      let out (C : ℕ → ℝ) := ∑ k ∈ range (q+1),
        C k*r₂^(k+1)*Real.exp (Cs*(1+a)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15)
      let Ctransport := ∑ j ∈ range (q+1), Hv j*r₂^j*Real.exp (Cv*(1+a)*(1+(j:ℝ))^16*(θ⁻¹)^15)
      let A₀ := a+θ*(1+a)
      let AforceAt : ℕ → ℝ := Nat.rec A₀ (fun _ a => a+θ*(1+a))
      let rForceAt : ℕ → ℝ := Nat.rec r₂ (fun _ s => 8*s)
      let forceCost (j : ℕ) := 4*rForceAt j*Real.exp (Cp*(1+AforceAt j)*2^16*(θ⁻¹)^15)
      let HforceAt : ℕ → ℝ := Nat.rec (out Sskew+out Sp+2*out So)
        (fun j h => h*(1+(2:ℝ)^q*(3*Ctransport*forceCost j)))
      let rf := ∑ j ∈ range (q+1), 2*(ρpos*((Dpos+1)*(4*rForceAt j)+2)*Real.exp (AforceAt j))
      let H₂ := ((1+Δinv/Rw)^(2*w)*Jinv)^(1/(2:ℝ≥0∞)).toReal * ∑ j ∈ range (q+1), HforceAt j
      let H₀ := ∑ j ∈ range (q+1), HforceAt j
      let Aforce := AforceAt q
      let Hq := ‖R₀.toContinuousLinearMap‖*H
      let rGram := 2*r*(1+3*Kf^2*Hq^2)
      let Ci := 2*Kf^2
      let Lp := max L (1+9*Ci*(6*Hq^2*((N:ℝ)+1)))
      let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
      let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
      let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
      let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
      let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
      let ρ := 2*max r rGram
      let cost (C : ℕ → ℝ) (o : ℕ) := ∑ j ∈ range (N+1),
        C j*ρ^(j+o)*Real.exp (Cg*(1+a)*(1+(↑(j+o):ℝ))^16*(θ⁻¹)^15)
      let Cq := cost (fun k => Hq*profileTimeFactor L k) 0
      let Cq₁ := cost (fun k => Hq*profileTimeFactor L k) 1
      let Cp := cost Pcap 0
      let Cb := cost Bcap 1
      let Cv := cost Acap 0
      let A := max (a+θ*(1+a)) Aforce
      let rUse := max r ρ
      let coercivity := (1-Kh*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*Lv)^2)
      let Amax := 2*Kf*(Hq*weight 1 a r)
      let Kbase := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Hq^2/coercivity))
      let D₀ := 1+Kbase*(Real.sqrt s*Amax)
      let K₀ := (1+Jprop)*max (max 1 D₀) (2*(Kbase*Real.sqrt s+(T-(s:ℝ))))
      let CP := 6*Kf^2*Cq
      let radius := 2*max (max (16*rUse*(1+3*Kf^2*Cq^2)) rf) 0*(1+K₀*(6*CP*Cq₁))
      let Hb := 2*K₀*(6*CP*(H₂+H₀))
      let sMix := max rUse (max rf radius)
      let Fb := (2:ℝ)^N*(3*Cp*(H₂+H₀))
      let HW := (Fb+Hb)*(1+3*Cb*(2:ℝ)^N)^N
      let A' : ℕ → ℝ := Nat.rec A (fun _ a => a+θ*(1+a))
      let R' : ℕ → ℝ := Nat.rec sMix (fun _ r => 8*r)
      let loss (j : ℕ) := 4*R' j*Real.exp (Cm*(1+A' j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*Cq*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*Cv*loss j)))
      let Rout (j : ℕ) := 2*(rUse*((d+1)*(4*R' j)+2)*Real.exp (A' j))
      let mul₂ := ((1+Δ/Rw)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal
      let Dκ := ∑ j ∈ range (N+1), (mul₂*HJ j+HJ j)
      let Aκ := ∑ j ∈ range (N+1), A' j
      let rκ := 1+∑ j ∈ range (N+1), Rout j
      ∀ {Ntot : ℕ}, n < Ntot → ∀ {dSound : ℝ}, 0 < dSound →
      (∀ t : I, ∀ y ∈ K, dSound ≤ |c (t,X (t,y))|) →
      ContDiffOn ℝ ∞ φ slab →
      EqOn b (spatialGradient φ) interior → EqOn (materialDerivative v φ) 0 interior →
      (∀ z ∈ interior, ⟪b z,a₁ z⟫ = 0) →
      (∀ w ∈ interior ×ˢ univ, V₀ 1 w = (f w • a₁ w.1,0)) →
      (∀ w ∈ interior ×ˢ univ, profileAngleDerivative (V₀ 1) w = (fθ w • a₁ w.1,0)) →
      (∀ j < n, EqOn (soundProfileCoefficient Ntot j old φ V₀) 0 (interior ×ˢ univ)) →
      (∀ j, 0 ≤ Cz j) →
      ProfileTotalJetBound T (soundFibreEquiv ∘ old) N 0 a r Cz →
      ∃ (R : SoundProfile) (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space)
        (R' : SoundProfile) (DP AP rP : ℝ),
        let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
        let Vnext := Function.update (Function.update V₀ n (fun z => V n z+(κ z,0))) (n+1) P
        0 ≤ Dκ ∧ 0 ≤ Aκ ∧ 1 ≤ rκ ∧ 0 ≤ DP ∧ 0 ≤ AP ∧ 1 ≤ rP ∧
        ContDiffOn ℝ ∞ R Ω ∧ EqOn R rem (interior ×ˢ univ) ∧ ContDiffOn ℝ ∞ κ Ω ∧
        (∀ x ∈ D, (0 < (s:ℝ) → totalTimeIntegral s.property.1
          (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) ∧
        (∀ x ∈ D, ∀ t : I, κ ((t,X (t,x.1)),x.2) = velocityJacobian X (t,x.1) (R₀ (W x t))) ∧
        (∀ z ∈ slab, Function.Periodic (fun β => κ (z,β)) p ∧ averageOf p (fun β => κ (z,β)) = 0) ∧
        (∀ z ∈ Ω, ⟪b z.1,κ z⟫ = 0) ∧ (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
          materialDerivative v (fun x => κ (x,β)) z =
            amplitudeRhs (velocityJacobian v z) (b z) (κ (z,β))-phaseTransverse (b z) (R (z,β)).fst) ∧
        ((∀ (t : I) y, X (t,-y) = -X (t,y)) →
          (∀ (t : I) x, v (t,-x) = -v (t,x)) →
          (∀ z ∈ slab, b (soundSpaceReflect z) = b z) → (∀ y ∈ K, -y ∈ K) →
          (∀ z ∈ Ω, R (soundProfileInputReflect z) = soundStateReflect (R z)) →
          ∀ z ∈ Ω, κ (soundProfileInputReflect z) = -κ z) ∧
        ContDiffOn ℝ ∞ R' Ω ∧ EqOn R' (fun z => R z+closedProfileSlowLinearization T old (fun u => (κ u,0)) z) Ω ∧
        ContDiffOn ℝ ∞ P Ω ∧ (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
        (∀ z ∈ slab, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
          ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • b z) ∧
            (-c z) • soundExchange (b z) (deriv (fun η => P (z,η)) β)+R' (z,β) = 0) ∧
        (∀ j ≤ n, EqOn (soundProfileCoefficient Ntot j old φ Vnext) 0 (interior ×ˢ univ)) ∧
        ∀ (t : I) j, j ≤ N → ∀ m,
          let Jκ := profileSlabTimeWordJet direction (α*g t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
          let JP := profileSlabTimeWordJet direction (α*g t)⁻¹ (profileSoundFibre P) j t m
          MemLp Jκ 2 (profileCylinderMeasure w Rw) ∧ lpNorm Jκ 2 (profileCylinderMeasure w Rw) ≤ Dκ*weight (m+j) Aκ rκ ∧
          MemLp Jκ ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm Jκ ∞ (profileCylinderMeasure 0 Rw) ≤ Dκ*weight (m+j) Aκ rκ ∧
          MemLp JP 2 (profileCylinderMeasure w Rw) ∧ lpNorm JP 2 (profileCylinderMeasure w Rw) ≤ DP*weight (m+j) AP rP ∧
          MemLp JP ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm JP ∞ (profileCylinderMeasure 0 Rw) ≤ DP*weight (m+j) AP rP := by
  obtain ⟨Cg,Cm,Cs,Cv,Cp,Ca,hCg,hCm,hCs,hCv,hCp,hCa,hBuild⟩ := exists_actual_transverseAcousticProfileStep_with_cost_and_reflection
  refine ⟨Cg,Cm,Cs,Cv,Cp,Ca,hCg,hCm,hCs,hCv,hCp,hCa,?_⟩
  intro T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁
    hρ hDp hPeak hKh hLv hJprop hGap N hN n hn O K hO hK hBall hCover X Y v b c m₀ hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu
    a₁ φ f fθ Cz p I slab interior Ω D direction R₀ e grad old V V₀ F₀ rem Kf q r₂ inv
    hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
    hAmp hNz hCoeffPos hProfPos hvJ hbJ hcJ hiJ hMWords hUWords hDispInv hDetInv hXJet
    hDisp hDet hYJet Kjet hDX hDY hVY
    Hd He CV Ks Sskew Sp slow phase angular So out Ctransport A₀ AforceAt rForceAt forceCost HforceAt rf H₂ H₀ Aforce
    Hq rGram Ci Lp Qcap Icap Pcap Bcap Acap ρ cost Cq Cq₁ Cp' Cb Cv' A rUse coercivity Amax Kbase D₀ K₀ CP radius Hb'
    sMix Fb HW A' R' loss HJ Rout mul₂ Dκ Aκ rκ Ntot hNtot dSound hdSound hSpeed hφ hGrad hTransport hOrth hFirst
    hFirstθ hCancel hCz hzJ
  obtain ⟨R,W,κ,Rnew,DP,AP,rP,hDκ,hAκ,hrκ,hDP,hAP,hrP,_,_,_,_,hData⟩ :=
    hBuild hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁ hρ hDp hPeak hKh hLv hJprop hGap
      N hN hn hO hK hBall hCover X Y v b c hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu a₁ φ f fθ Cz
      hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
      hAmp hNz hCoeffPos hProfPos hvJ hbJ hcJ hiJ hMWords hUWords hDispInv hDetInv hXJet hDisp hDet hYJet hDX hDY hVY
      hNtot hdSound hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hzJ
  exact ⟨R,W,κ,Rnew,DP,AP,rP,hDκ,hAκ,hrκ,hDP,hAP,hrP,hData⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 68000000 in
theorem exists_actual_transverseAcousticProfileStep :
    ∃ Cg Cm Cs Cv Cp Ca : ℝ, 0 < Cg ∧ 0 < Cm ∧ 0 < Cs ∧ 0 < Cv ∧ 0 < Cp ∧ 0 < Ca ∧
    ∀ {T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop : ℝ}
      (hT : 0 < T) (s : Icc (0:ℝ) T) (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ w) (_ : 0 < Rw)
      (_ : 0 ≤ d) (_ : 0 ≤ a) (_ : 1 ≤ r) (_ : 0 ≤ H) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Peak) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
      (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2) (N : ℕ) (_ : 0 < N) {n : ℕ} (_ : 2 ≤ n)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
      (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ)
      (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
      (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ) (f fθ : SpaceTime × ℝ → ℝ) (Cz : ℕ → ℝ),
      let p := 2*Real.pi
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      let interior := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let Ω := slab ×ˢ (univ : Set ℝ)
      let D := O ×ˢ (univ : Set ℝ)
      let direction := transverseLabelAngleAxis
      let R₀ := fixedTransverseFrame m₀ hm₀
      let e := chaplyginEnthalpy (fun z => (c z)⁻¹)
      let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
      let old (z : SpaceTime) : SoundState := (v z,c z)
      let V (j : ℕ) (z : SpaceTime × ℝ) := M j z.1+U j z
      let V₀ := Function.update V n (U n)
      let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(U n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let rem (z : SpaceTime × ℝ) := profileLinearized old (V n) z+profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(V n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let Kf := 1+H
      let q := N-1
      let r₂ := 2*r
      let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
      ClosedSlabFlowRegularity T X v →
      ContDiffOn ℝ ∞ X slab → ContDiffOn ℝ ∞ Y slab → ContDiffOn ℝ ∞ v slab →
      ContDiffOn ℝ ∞ c slab → ContDiffOn ℝ ∞ b slab → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ σ Ω →
      (∀ (t : I) y, Y (t,X (t,y)) = y ∧ X (t,Y (t,y)) = y) →
      (∀ y ∈ O, ∀ (t : I), b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
      (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c z)⁻¹) v (t,x) = 0) →
      (∀ y ∈ O, ∀ (t : I), t ≤ s → ‖velocityJacobian v (flowLift X (t,y))‖ ≤ Lv) →
      (∀ y ∈ O, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
      (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) slab ∧ ContDiffOn ℝ ∞ (U i) Ω ∧
        ∀ z ∈ slab, Function.Periodic (fun β => U i (z,β)) p) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) y, y ∉ K → ∀ β, U i ((t,X (t,y)),β) = 0) →
      (∀ z ∈ slab, averageOf p (fun β => U n (z,β)) = 0) → (U n = fun z => (ell z • b z.1,σ z)) →
      (∀ z ∈ interior, soundJetResidual (old z) (fderiv ℝ (M n) z)+soundSpaceOperator (M n z) (fderiv ℝ old z) =
        -averageOf p (fun β => F₀ (z,β))) →
      (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
      (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
        (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
        (∀ x (t : I), Q₁ x t = (velocityJacobian v (flowLift X (t,x))).comp (Q x t)) →
        ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
          (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
          ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
      (∀ t, α*g t ≤ Peak) → (∀ z ∈ slab, b z ≠ 0) →
      (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
      (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
      ProfileTotalJetBound T v q 0 a r Hv → ProfileTotalJetBound T b N 0 a r Hb →
      ProfileTotalJetBound T c N 0 a r Hc → ProfileTotalJetBound T inv q 0 a r Hi →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ N → ∀ m x,
        ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x m‖ ≤
          Hm i j*weight (m+j) a r₂) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ N+(if i=n then 1 else 0) → ∀ m,
        let u := profileSlabTimeWordJet direction (α*g t)⁻¹ (profileSoundFibre (U i)) j t m
        MemLp u 2 (profileCylinderMeasure w Rw) ∧ lpNorm u 2 (profileCylinderMeasure w Rw) ≤ Hu i j*weight (m+j) a r₂ ∧
        MemLp u ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm u ∞ (profileCylinderMeasure 0 Rw) ≤ Hu i j*weight (m+j) a r₂) →
      (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
      (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
      (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j a ρpos) →
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
      (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ d*weight k a r) →
      let Kjet (k : ℕ) := H*profileTimeFactor L k
      ProfileTotalJetBound T (velocityJacobian X) N 0 a r Kjet →
      ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 a r Kjet →
      ProfileTotalJetBound T (v ∘ flowLift X) N 0 a r Kjet →
      let Hd (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
      let He (k : ℕ) := ∑ j ∈ range (k+1), 3*Hd j*Hu n (k-j)
      let CV (i j : ℕ) := Hm i j+Peak*Hu i j
      let Ks (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hb (j-i))
      let Sskew (k : ℕ) := ∑ j ∈ range (k+1), 3*Ks j*He (k-j)
      let Sp (k : ℕ) := ∑ j ∈ range (k+1), 3*Hc j*Hu n (k-j)
      let slow (k : ℕ) (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), CV ij.2 j*Hu ij.1 (k-j)) +
         18*(∑ j ∈ range (k+1), Hm ij.1 j*Hu ij.2 (k-j))
      let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(A*Hb l)*CV i (j-l)
      let angular (k : ℕ) (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase A i j*Hu l (k-j)
      let So (k : ℕ) := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij) +
        (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) + angular k 1 n 1
      let out (C : ℕ → ℝ) := ∑ k ∈ range (q+1),
        C k*r₂^(k+1)*Real.exp (Cs*(1+a)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15)
      let Ctransport := ∑ j ∈ range (q+1), Hv j*r₂^j*Real.exp (Cv*(1+a)*(1+(j:ℝ))^16*(θ⁻¹)^15)
      let A₀ := a+θ*(1+a)
      let AforceAt : ℕ → ℝ := Nat.rec A₀ (fun _ a => a+θ*(1+a))
      let rForceAt : ℕ → ℝ := Nat.rec r₂ (fun _ s => 8*s)
      let forceCost (j : ℕ) := 4*rForceAt j*Real.exp (Cp*(1+AforceAt j)*2^16*(θ⁻¹)^15)
      let HforceAt : ℕ → ℝ := Nat.rec (out Sskew+out Sp+2*out So)
        (fun j h => h*(1+(2:ℝ)^q*(3*Ctransport*forceCost j)))
      let rf := ∑ j ∈ range (q+1), 2*(ρpos*((Dpos+1)*(4*rForceAt j)+2)*Real.exp (AforceAt j))
      let H₂ := ((1+Δinv/Rw)^(2*w)*Jinv)^(1/(2:ℝ≥0∞)).toReal * ∑ j ∈ range (q+1), HforceAt j
      let H₀ := ∑ j ∈ range (q+1), HforceAt j
      let Aforce := AforceAt q
      let Hq := ‖R₀.toContinuousLinearMap‖*H
      let rGram := 2*r*(1+3*Kf^2*Hq^2)
      let Ci := 2*Kf^2
      let Lp := max L (1+9*Ci*(6*Hq^2*((N:ℝ)+1)))
      let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
      let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
      let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
      let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
      let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
      let ρ := 2*max r rGram
      let cost (C : ℕ → ℝ) (o : ℕ) := ∑ j ∈ range (N+1),
        C j*ρ^(j+o)*Real.exp (Cg*(1+a)*(1+(↑(j+o):ℝ))^16*(θ⁻¹)^15)
      let Cq := cost (fun k => Hq*profileTimeFactor L k) 0
      let Cq₁ := cost (fun k => Hq*profileTimeFactor L k) 1
      let Cp := cost Pcap 0
      let Cb := cost Bcap 1
      let Cv := cost Acap 0
      let A := max (a+θ*(1+a)) Aforce
      let rUse := max r ρ
      let coercivity := (1-Kh*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*Lv)^2)
      let Amax := 2*Kf*(Hq*weight 1 a r)
      let Kbase := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Hq^2/coercivity))
      let D₀ := 1+Kbase*(Real.sqrt s*Amax)
      let K₀ := (1+Jprop)*max (max 1 D₀) (2*(Kbase*Real.sqrt s+(T-(s:ℝ))))
      let CP := 6*Kf^2*Cq
      let radius := 2*max (max (16*rUse*(1+3*Kf^2*Cq^2)) rf) 0*(1+K₀*(6*CP*Cq₁))
      let Hb := 2*K₀*(6*CP*(H₂+H₀))
      let sMix := max rUse (max rf radius)
      let Fb := (2:ℝ)^N*(3*Cp*(H₂+H₀))
      let HW := (Fb+Hb)*(1+3*Cb*(2:ℝ)^N)^N
      let A' : ℕ → ℝ := Nat.rec A (fun _ a => a+θ*(1+a))
      let R' : ℕ → ℝ := Nat.rec sMix (fun _ r => 8*r)
      let loss (j : ℕ) := 4*R' j*Real.exp (Cm*(1+A' j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*Cq*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*Cv*loss j)))
      let Rout (j : ℕ) := 2*(rUse*((d+1)*(4*R' j)+2)*Real.exp (A' j))
      let mul₂ := ((1+Δ/Rw)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal
      let Dκ := ∑ j ∈ range (N+1), (mul₂*HJ j+HJ j)
      let Aκ := ∑ j ∈ range (N+1), A' j
      let rκ := 1+∑ j ∈ range (N+1), Rout j
      ∀ {Ntot : ℕ}, n < Ntot → ∀ {dSound : ℝ}, 0 < dSound →
      (∀ t : I, ∀ y ∈ K, dSound ≤ |c (t,X (t,y))|) →
      ContDiffOn ℝ ∞ φ slab →
      EqOn b (spatialGradient φ) interior → EqOn (materialDerivative v φ) 0 interior →
      (∀ z ∈ interior, ⟪b z,a₁ z⟫ = 0) →
      (∀ w ∈ interior ×ˢ univ, V₀ 1 w = (f w • a₁ w.1,0)) →
      (∀ w ∈ interior ×ˢ univ, profileAngleDerivative (V₀ 1) w = (fθ w • a₁ w.1,0)) →
      (∀ j < n, EqOn (soundProfileCoefficient Ntot j old φ V₀) 0 (interior ×ˢ univ)) →
      (∀ j, 0 ≤ Cz j) →
      ProfileTotalJetBound T (soundFibreEquiv ∘ old) N 0 a r Cz →
      ∃ (R : SoundProfile) (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space)
        (R' : SoundProfile) (DP AP rP : ℝ),
        let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
        let Vnext := Function.update (Function.update V₀ n (fun z => V n z+(κ z,0))) (n+1) P
        0 ≤ Dκ ∧ 0 ≤ Aκ ∧ 1 ≤ rκ ∧ 0 ≤ DP ∧ 0 ≤ AP ∧ 1 ≤ rP ∧
        ContDiffOn ℝ ∞ R Ω ∧ EqOn R rem (interior ×ˢ univ) ∧ ContDiffOn ℝ ∞ κ Ω ∧
        (∀ x ∈ D, (0 < (s:ℝ) → totalTimeIntegral s.property.1
          (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) ∧
        (∀ x ∈ D, ∀ t : I, κ ((t,X (t,x.1)),x.2) = velocityJacobian X (t,x.1) (R₀ (W x t))) ∧
        (∀ z ∈ slab, Function.Periodic (fun β => κ (z,β)) p ∧ averageOf p (fun β => κ (z,β)) = 0) ∧
        (∀ z ∈ Ω, ⟪b z.1,κ z⟫ = 0) ∧ (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
          materialDerivative v (fun x => κ (x,β)) z =
            amplitudeRhs (velocityJacobian v z) (b z) (κ (z,β))-phaseTransverse (b z) (R (z,β)).fst) ∧
        ContDiffOn ℝ ∞ R' Ω ∧ EqOn R' (fun z => R z+closedProfileSlowLinearization T old (fun u => (κ u,0)) z) Ω ∧
        ContDiffOn ℝ ∞ P Ω ∧ (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
        (∀ z ∈ slab, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
          ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • b z) ∧
            (-c z) • soundExchange (b z) (deriv (fun η => P (z,η)) β)+R' (z,β) = 0) ∧
        (∀ j ≤ n, EqOn (soundProfileCoefficient Ntot j old φ Vnext) 0 (interior ×ˢ univ)) ∧
        ∀ (t : I) j, j ≤ N → ∀ m,
          let Jκ := profileSlabTimeWordJet direction (α*g t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
          let JP := profileSlabTimeWordJet direction (α*g t)⁻¹ (profileSoundFibre P) j t m
          MemLp Jκ 2 (profileCylinderMeasure w Rw) ∧ lpNorm Jκ 2 (profileCylinderMeasure w Rw) ≤ Dκ*weight (m+j) Aκ rκ ∧
          MemLp Jκ ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm Jκ ∞ (profileCylinderMeasure 0 Rw) ≤ Dκ*weight (m+j) Aκ rκ ∧
          MemLp JP 2 (profileCylinderMeasure w Rw) ∧ lpNorm JP 2 (profileCylinderMeasure w Rw) ≤ DP*weight (m+j) AP rP ∧
          MemLp JP ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm JP ∞ (profileCylinderMeasure 0 Rw) ≤ DP*weight (m+j) AP rP := by
  obtain ⟨Cg,Cm,Cs,Cv,Cp,Ca,hCg,hCm,hCs,hCv,hCp,hCa,hBuild⟩ := exists_actual_transverseAcousticProfileStep_with_reflection
  refine ⟨Cg,Cm,Cs,Cv,Cp,Ca,hCg,hCm,hCs,hCv,hCp,hCa,?_⟩
  intro T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁
    hρ hDp hPeak hKh hLv hJprop hGap N hN n hn O K hO hK hBall hCover X Y v b c m₀ hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu
    a₁ φ f fθ Cz p I slab interior Ω D direction R₀ e grad old V V₀ F₀ rem Kf q r₂ inv
    hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
    hAmp hNz hCoeffPos hProfPos hvJ hbJ hcJ hiJ hMWords hUWords hDispInv hDetInv hXJet
    hDisp hDet hYJet Kjet hDX hDY hVY
    Hd He CV Ks Sskew Sp slow phase angular So out Ctransport A₀ AforceAt rForceAt forceCost HforceAt rf H₂ H₀ Aforce
    Hq rGram Ci Lp Qcap Icap Pcap Bcap Acap ρ cost Cq Cq₁ Cp' Cb Cv' A rUse coercivity Amax Kbase D₀ K₀ CP radius Hb'
    sMix Fb HW A' R' loss HJ Rout mul₂ Dκ Aκ rκ Ntot hNtot dSound hdSound hSpeed hφ hGrad hTransport hOrth hFirst
    hFirstθ hCancel hCz hzJ
  obtain ⟨R,W,κ,Rnew,DP,AP,rP,hDκ,hAκ,hrκ,hDP,hAP,hrP,hR,hREq,hκ,hWindow,hFrame,hκAng,hκOrth,hκOff,
      hκRate,_,hRnew,hRnewEq,hP,hPOff,hPAng,hCoeff,hBounds⟩ :=
    hBuild hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁ hρ hDp hPeak hKh hLv hJprop hGap
      N hN hn hO hK hBall hCover X Y v b c hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu a₁ φ f fθ Cz
      hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
      hAmp hNz hCoeffPos hProfPos hvJ hbJ hcJ hiJ hMWords hUWords hDispInv hDetInv hXJet hDisp hDet hYJet hDX hDY hVY
      hNtot hdSound hSpeed hφ hGrad hTransport hOrth hFirst hFirstθ hCancel hCz hzJ
  exact ⟨R,W,κ,Rnew,DP,AP,rP,hDκ,hAκ,hrκ,hDP,hAP,hrP,hR,hREq,hκ,hWindow,hFrame,hκAng,hκOrth,hκOff,
    hκRate,hRnew,hRnewEq,hP,hPOff,hPAng,hCoeff,hBounds⟩

end ChaplyginBlowup.Acoustic
