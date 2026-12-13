import ChaplyginBlowup.SoundProfileActualQuantitativeTransverseStage
import ChaplyginBlowup.SoundProfileTransverseLabelSourceFromHierarchy

/-! Solve the forced transverse equation on the physical flow after
selecting the actual mean. The source budget is built from the earlier
profiles and reads one fewer slow time derivative than the output. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 38000000 in
theorem exists_closedProfileTransverseStage_of_precedingProfiles_with_reflection :
    ∃ Cg Cm Cs Cv Cp : ℝ, 0 < Cg ∧ 0 < Cm ∧ 0 < Cs ∧ 0 < Cv ∧ 0 < Cp ∧
    ∀ {T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop : ℝ}
      (hT : 0 < T) (s : Icc (0:ℝ) T) (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ w) (_ : 0 < Rw)
      (_ : 0 ≤ d) (_ : 0 ≤ a) (_ : 1 ≤ r) (_ : 0 ≤ H) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Peak) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
      (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2) (N : ℕ) (_ : 0 < N) {n : ℕ} (_ : 2 ≤ n)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
      (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ)
      (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ),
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
      ProfileTotalJetBound T v q 0 a r Hv → ProfileTotalJetBound T b q 0 a r Hb →
      ProfileTotalJetBound T c q 0 a r Hc → ProfileTotalJetBound T inv q 0 a r Hi →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ q → ∀ m x,
        ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x m‖ ≤
          Hm i j*weight (m+j) a r₂) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ q → ∀ m,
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
      ∃ (R : SoundProfile) (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space),
        ContDiffOn ℝ ∞ R Ω ∧ EqOn R rem (interior ×ˢ univ) ∧
        (∀ (t : I) y, y ∉ K → ∀ β, R ((t,X (t,y)),β) = 0) ∧ ContDiffOn ℝ ∞ κ Ω ∧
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
        ∀ (t : I) j, j ≤ N → ∀ m,
          let jet := profileSlabTimeWordJet direction (α*g t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
          MemLp jet 2 (profileCylinderMeasure w Rw) ∧ lpNorm jet 2 (profileCylinderMeasure w Rw) ≤
            (((1+Δ/Rw)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal*HJ j)*weight m (A' j) (Rout j) ∧
          MemLp jet ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm jet ∞ (profileCylinderMeasure 0 Rw) ≤ HJ j*weight m (A' j) (Rout j) := by
  obtain ⟨Cg,Cm,hCg,hCm,hStage⟩ := exists_closedProfileTransverseStage_of_sourceBudget_and_flow_with_reflection
  obtain ⟨Cs,Cv,Cp,hCs,hCv,hCp,hLabel⟩ := exists_profile_transverseLabelSource_of_precedingProfiles
  refine ⟨Cg,Cm,Cs,Cv,Cp,hCg,hCm,hCs,hCv,hCp,?_⟩
  intro T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁
    hρ hDp hPeak hKh hLv hJprop hGap N hN n hn O K hO hK hBall hCover X Y v b c m₀ hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu
    p I slab interior Ω D direction R₀ e grad old V V₀ F₀ rem Kf q r₂ inv
    hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
    hAmp hNz hCoeffPos hProfPos hvJ hbJ hcJ hiJ hMWords hUWords hDispInv hDetInv hXJet
    hDisp hDet hYJet Kjet hDX hDY hVY
    Hd He CV Ks Sskew Sp slow phase angular So out Ctransport A₀ AforceAt rForceAt forceCost HforceAt rf H₂ H₀ Aforce
    Hq rGram Ci Lp Qcap Icap Pcap Bcap Acap ρ cost Cq Cq₁ Cp' Cb Cv' A rUse coercivity Amax Kbase D₀ K₀ CP radius Hb'
    sMix Fb HW A' R' loss HJ Rout
  obtain ⟨hF,h₂,h₀,hrf,hAf,hBudget⟩ :=
    hLabel (ℓ := ℓ) (w := w) (R := Rw) (Δ := Δinv) (J := Jinv) hT (by omega : 1 ≤ n)
      q X Y v b c ell σ M U g Hv Hb Hc Hi Hm Hu hw hRw ha hr hρ hDp hPeak hθ hθ₁ hCoeffPos hProfPos
      (fun t => ⟨mul_pos hα (hg t),hAmp t⟩) hX hY hv hb hc hell hNz hFamily hPol hvJ hbJ hcJ hiJ hMWords hUWords
      hFlow.path_rate (fun t x => (hInv t x).1) (fun t x => (hInv t x).2) hDispInv hDetInv hXJet
  exact hStage hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁ hAf hrf h₂ h₀ hKh hLv hJprop hGap
    N hN hn hO hK hBall hCover X Y v b c hm₀ ell σ M U g
    hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
    hF (fun t j hj m => hBudget t j (by omega : j ≤ q) m) hDisp hDet hYJet hDX hDY hVY

set_option maxHeartbeats 38000000 in
theorem exists_closedProfileTransverseStage_of_precedingProfiles :
    ∃ Cg Cm Cs Cv Cp : ℝ, 0 < Cg ∧ 0 < Cm ∧ 0 < Cs ∧ 0 < Cv ∧ 0 < Cp ∧
    ∀ {T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop : ℝ}
      (hT : 0 < T) (s : Icc (0:ℝ) T) (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ w) (_ : 0 < Rw)
      (_ : 0 ≤ d) (_ : 0 ≤ a) (_ : 1 ≤ r) (_ : 0 ≤ H) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Peak) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
      (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2) (N : ℕ) (_ : 0 < N) {n : ℕ} (_ : 2 ≤ n)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
      (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ)
      (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ),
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
      ProfileTotalJetBound T v q 0 a r Hv → ProfileTotalJetBound T b q 0 a r Hb →
      ProfileTotalJetBound T c q 0 a r Hc → ProfileTotalJetBound T inv q 0 a r Hi →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ q → ∀ m x,
        ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x m‖ ≤
          Hm i j*weight (m+j) a r₂) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ q → ∀ m,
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
      ∃ (R : SoundProfile) (W : Space × ℝ → Trace T P₂) (κ : SpaceTime × ℝ → Space),
        ContDiffOn ℝ ∞ R Ω ∧ EqOn R rem (interior ×ˢ univ) ∧
        (∀ (t : I) y, y ∉ K → ∀ β, R ((t,X (t,y)),β) = 0) ∧ ContDiffOn ℝ ∞ κ Ω ∧
        (∀ x ∈ D, (0 < (s:ℝ) → totalTimeIntegral s.property.1
          (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) ∧
        (∀ x ∈ D, ∀ t : I, κ ((t,X (t,x.1)),x.2) = velocityJacobian X (t,x.1) (R₀ (W x t))) ∧
        (∀ z ∈ slab, Function.Periodic (fun β => κ (z,β)) p ∧ averageOf p (fun β => κ (z,β)) = 0) ∧
        (∀ z ∈ Ω, ⟪b z.1,κ z⟫ = 0) ∧ (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
          materialDerivative v (fun x => κ (x,β)) z =
            amplitudeRhs (velocityJacobian v z) (b z) (κ (z,β))-phaseTransverse (b z) (R (z,β)).fst) ∧
        ∀ (t : I) j, j ≤ N → ∀ m,
          let jet := profileSlabTimeWordJet direction (α*g t)⁻¹ (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
          MemLp jet 2 (profileCylinderMeasure w Rw) ∧ lpNorm jet 2 (profileCylinderMeasure w Rw) ≤
            (((1+Δ/Rw)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal*HJ j)*weight m (A' j) (Rout j) ∧
          MemLp jet ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm jet ∞ (profileCylinderMeasure 0 Rw) ≤ HJ j*weight m (A' j) (Rout j) := by
  obtain ⟨Cg,Cm,Cs,Cv,Cp,hCg,hCm,hCs,hCv,hCp,hBuild⟩ := exists_closedProfileTransverseStage_of_precedingProfiles_with_reflection
  refine ⟨Cg,Cm,Cs,Cv,Cp,hCg,hCm,hCs,hCv,hCp,?_⟩
  intro T α ℓ w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁
    hρ hDp hPeak hKh hLv hJprop hGap N hN n hn O K hO hK hBall hCover X Y v b c m₀ hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu
    p I slab interior Ω D direction R₀ e grad old V V₀ F₀ rem Kf q r₂ inv
    hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
    hAmp hNz hCoeffPos hProfPos hvJ hbJ hcJ hiJ hMWords hUWords hDispInv hDetInv hXJet
    hDisp hDet hYJet Kjet hDX hDY hVY
    Hd He CV Ks Sskew Sp slow phase angular So out Ctransport A₀ AforceAt rForceAt forceCost HforceAt rf H₂ H₀ Aforce
    Hq rGram Ci Lp Qcap Icap Pcap Bcap Acap ρ cost Cq Cq₁ Cp' Cb Cv' A rUse coercivity Amax Kbase D₀ K₀ CP radius Hb'
    sMix Fb HW A' R' loss HJ Rout
  obtain ⟨R,W,κ,hRs,hRem,hRoff,hκ,hHistory,hFrame,hRP,hOrth,hκOff,hMat,_,hEst⟩ :=
    hBuild hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁ hρ hDp hPeak hKh hLv hJprop hGap
      N hN hn hO hK hBall hCover X Y v b c hm₀ ell σ M U g Hv Hb Hc Hi Hm Hu
      hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hVel hCurv hFamily hUoff hUMean hPol hMeanEq hg hHist hProp
      hAmp hNz hCoeffPos hProfPos hvJ hbJ hcJ hiJ hMWords hUWords hDispInv hDetInv hXJet hDisp hDet hYJet hDX hDY hVY
  exact ⟨R,W,κ,hRs,hRem,hRoff,hκ,hHistory,hFrame,hRP,hOrth,hκOff,hMat,hEst⟩

end ChaplyginBlowup.Acoustic
