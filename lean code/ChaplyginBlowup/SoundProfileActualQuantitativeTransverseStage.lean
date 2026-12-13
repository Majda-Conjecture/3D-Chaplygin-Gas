import ChaplyginBlowup.SoundProfileActualTransverseRemainder
import ChaplyginBlowup.SoundProfileClosedTransverseFromActualFlow
import ChaplyginBlowup.SoundProfileTransverseFromHistoryToPhysical
import ChaplyginBlowup.ProfileClosedGramUniformOfActualFlow

/-! The quantitative transverse substep of the finite induction. The
actual remainder, constrained trajectory, material equation and physical
mixed estimates use the same previous profiles and the same closed flow. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

private theorem profile_weight_le_of_parameter_le {a A r ρ : ℝ} (ha : a ≤ A) (hr : 0 ≤ r) (hrρ : r ≤ ρ) (m : ℕ) :
    weight m a r ≤ weight m A ρ := by
  have hρ : 0 ≤ ρ := hr.trans hrρ
  unfold weight
  gcongr

set_option maxHeartbeats 26500000 in
theorem exists_closedProfileTransverseStage_of_sourceBudget_and_flow_with_reflection :
    ∃ Cg Cm : ℝ, 0 < Cg ∧ 0 < Cm ∧
    ∀ {T α ℓ w Rw Δ Jdet d a r H L θ Aforce rf H₂ H₀ Kh Lv Jprop : ℝ}
      (hT : 0 < T) (s : Icc (0:ℝ) T) (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ w) (_ : 0 < Rw)
      (_ : 0 ≤ d) (_ : 0 ≤ a) (_ : 1 ≤ r) (_ : 0 ≤ H) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 0 ≤ Aforce) (_ : 0 ≤ rf) (_ : 0 ≤ H₂) (_ : 0 ≤ H₀) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
      (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2) (N : ℕ) (_ : 0 < N) {n : ℕ} (_ : 2 ≤ n)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
      (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ),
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
      let G := meanProfileIntegrandWithin slab n b V
      let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(U n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let rem (z : SpaceTime × ℝ) := profileLinearized old (V n) z+profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(V n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G ((z.1,X (z.1,z.2.1)),z.2.2)
      let Kf := 1+H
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
      ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set (Space × ℝ))) →
      (∀ (t : I) j, j < N → ∀ m,
        let u (y : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet direction (α*g t)⁻¹ F j t m y.val
        MemLp u 2 (transverseWeightedLabelAngleMeasure ℓ w Rw) ∧
          lpNorm u 2 (transverseWeightedLabelAngleMeasure ℓ w Rw) ≤ H₂*weight m Aforce rf ∧
        MemLp u ∞ (transverseLabelAngleMeasure ℓ) ∧ lpNorm u ∞ (transverseLabelAngleMeasure ℓ) ≤ H₀*weight m Aforce rf) →
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
      (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ d*weight k a r) →
      let Kjet (k : ℕ) := H*profileTimeFactor L k
      ProfileTotalJetBound T (velocityJacobian X) N 0 a r Kjet →
      ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 a r Kjet →
      ProfileTotalJetBound T (v ∘ flowLift X) N 0 a r Kjet →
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
  obtain ⟨Cg,hCg,hGram⟩ := exists_closedGram_uniformLabelAngle_of_actualFlow (E := P₂)
  obtain ⟨Cm,hCm,hMixed⟩ := exists_closedProfile_transversePhysicalMixed_of_history_and_actualForce (E := P₂)
  refine ⟨Cg,Cm,hCg,hCm,?_⟩
  intro T α ℓ w Rw Δ Jdet d a r H L θ Aforce rf H₂ H₀ Kh Lv Jprop hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁
    hAf hrf h₂ h₀ hKh hLv hJprop hGap N hN n hn O K hO hK hBall hCover X Y v b c m₀ hm₀ ell σ M U g
    p I slab interior Ω D direction R₀ e grad old V V₀ G F₀ rem F Kf hFlow hX hY hv hc hb hell hσ hInv hPhase
    hMom hGrad hCurv hFamily hOff hZero hPol hMean hg hgHist hProp hF hForce hDisp hDet hYj Kjet hDX hDY hVel
    Hq rGram Ci Lp Qcap Icap Pcap Bcap Acap ρ cost Cq Cq₁ Cp Cb Cv A rUse coercivity Amax Kbase D₀ K₀ CP radius Hb sMix Fb HW A' R' loss HJ Rout
  have hp : 0 < p := by dsimp only [p]; positivity
  have hYX (t : I) (y : Space) := (hInv t y).1
  have hXY (t : I) (y : Space) := (hInv t y).2
  obtain ⟨R,hRs,hRem,hPer,hRoff,hEq⟩ := exists_closedProfileTransverseRemainder_of_splitProfiles hT hp hn hO hK
    hm₀ hFlow ell σ M U hX hY hv hc hb hell hσ hInv hPhase hFamily hOff hZero hPol hMean
  obtain ⟨_,_,_,hdiff⟩ := profile_lagrangianFlowDifferentials hT X Y v hX hY hv hFlow.path_rate hYX hXY
  have hInverse (y : Space) (_ : y ∈ O) (t : I) : ‖inverseFlowJacobian X (t,y)‖ ≤ Kf := by
    let Fₓ := velocityJacobian X (t,y)
    let Gₓ := velocityJacobian Y (flowLift X (t,y))
    have hFG : Fₓ*Gₓ = 1 := (hdiff t y).1
    have hIdent : inverseFlowJacobian X (t,y) = Gₓ := by
      change Ring.inverse Fₓ = Gₓ
      calc
        _ = Ring.inverse Fₓ*(Fₓ*Gₓ) := by rw [hFG,mul_one]
        _ = _ := Ring.inverse_mul_cancel_left _ _ (hFlow.jacobian_isUnit t y)
    rw [hIdent]
    have hB : ‖Gₓ‖ ≤ H := by
      simpa [profileSlabTimeSlice,weight,profileTimeFactor,Kjet,Function.comp_apply] using hDY t 0 (Nat.zero_le N) y 0
    exact hB.trans (le_add_of_nonneg_left zero_le_one)
  have hKf : 0 < Kf := by dsimp only [Kf]; positivity
  obtain ⟨Q,Q₁,J,Hcurv,W,κ,hQ,hQ₁,hW,hκ,_,_,hFrame,hRate₁,hFiberRange,hHistory,hRate,hRead,hRP,hOrth,hκOff,hMat,hReflect⟩ :=
    exists_closedProfileTransverse_of_actualFlow_with_reflection hT s hKh hKf hLv hGap hO hK (hBall.trans hCover) hm₀ hFlow R
      hX hY hv hc hb hRs hYX hXY hMom hPhase hPer hRoff hGrad hCurv hInverse
  have hQval (y : Space) (t : I) := (hFrame y t).1
  have hQ₁val (y : Space) (t : I) : Q₁ y t = (velocityJacobian v (flowLift X (t,y))).comp (Q y t) :=
    ((hFrame y t).2.1).trans (congrArg (fun A : Space →L[ℝ] Space => A.comp (Q y t)) (hFrame y t).2.2.1)
  obtain ⟨hQf,hQ₁f,hP,hLow,_,hCq,hCq₁,hCp,hCb,hCv,hCoeffs⟩ :=
    hGram hT hO X Y v R₀ N Q Q₁ ha hr hH hL hθ hθ₁ hX hY hv hFlow.path_rate hYX hXY hDX hDY hVel
      (fun y _ t => hQval y t) (fun y _ t => hQ₁val y t)
  have hA : 0 ≤ A := hAf.trans (le_max_right _ _)
  have hrUse : 1 ≤ rUse := hr.trans (le_max_left _ _)
  have hρ : 0 ≤ ρ := by dsimp only [ρ,rGram]; positivity
  have hWeights (m : ℕ) : weight m (a+θ*(1+a)) ρ ≤ weight m A rUse :=
    profile_weight_le_of_parameter_le (le_max_left _ _) hρ (le_max_right _ _) m
  have hQmax : 0 ≤ Hq := mul_nonneg (norm_nonneg _) hH
  have hQ₁max : 0 ≤ Hq*weight 1 a r := mul_nonneg hQmax (by unfold weight; positivity)
  have hVcap (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) (y : transverseLabelAngleRegion ℓ) :=
    hCoeffs t j hj y.val (hCover y.property.1) m
  have hJets (t : I) (y : transverseLabelAngleRegion ℓ) (m : ℕ) :
      ‖orderedWordJet direction (fun x => Q x.1 t) y.val m‖ ≤ Cq*weight m A rUse ∧
      ‖orderedWordJet direction (fun x => Q₁ x.1 t) y.val m‖ ≤ Cq₁*weight m A rUse := by
    have h := hVcap t 0 (Nat.zero_le N) m y
    have hSlice (Z : Space → Trace T (P₂ →L[ℝ] Space)) :
        profileSlabTimeSlice T (fun z : ℝ × (Space × ℝ) =>
          Z z.2.1 (projIcc 0 T hT.le z.1)) 0 t = fun x => Z x.1 t := by
      funext x
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero,projIcc_of_mem hT.le t.property,Subtype.eta]
    refine ⟨?_,?_⟩
    · have h1 := h.1.trans (mul_le_mul_of_nonneg_left (hWeights m) hCq)
      change ‖orderedWordJet direction (profileSlabTimeSlice T (fun z =>
        Q z.2.1 (projIcc 0 T hT.le z.1)) 0 t) y.val m‖ ≤ Cq*weight m A rUse at h1
      simpa only [hSlice Q] using h1
    · have h1 := h.2.1.trans (mul_le_mul_of_nonneg_left (hWeights m) hCq₁)
      change ‖orderedWordJet direction (profileSlabTimeSlice T (fun z =>
        Q₁ z.2.1 (projIcc 0 T hT.le z.1)) 0 t) y.val m‖ ≤ Cq₁*weight m A rUse at h1
      simpa only [hSlice Q₁] using h1
  have hForcing (t : I) (j : ℕ) (hj : j < N) (m : ℕ) := by
    obtain ⟨hM₂,hB₂,hM₀,hB₀⟩ := hForce t j hj m
    have hM := profile_weight_le_of_parameter_le (le_max_right _ _ : Aforce ≤ A) hrf (le_refl rf) m
    exact And.intro hM₂ (And.intro (hB₂.trans (mul_le_mul_of_nonneg_left hM h₂))
      (And.intro hM₀ (hB₀.trans (mul_le_mul_of_nonneg_left hM h₀))))
  have hYcap (t : I) (k : ℕ) (hk : 0 < k) (x : Space) :
      ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ d*weight k A rUse := by
    have haA : a ≤ A :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ θ*(1+a))).trans (le_max_left _ _)
    have hrR : r ≤ rUse := le_max_left _ _
    exact (hYj t k hk x).trans (mul_le_mul_of_nonneg_left
      (profile_weight_le_of_parameter_le haA (zero_le_one.trans hr) hrR k) hd)
  have hJvel (y : Space) (hy : y ∈ O) (t : I) (ht : t ≤ s) : ‖J y t‖ ≤ Lv := by
    rw [(hFrame y t).2.2.1]
    exact hGrad y hy t ht
  have hHcurv (y : Space) (hy : y ∈ O) (t : I) (ht : t ≤ s) (u : Space) : ⟪Hcurv y t u,u⟫ ≤ Kh*‖u‖^2 := by
    rw [(hFrame y t).2.2.2.1]
    exact hCurv y hy t ht u
  have hEst := hMixed hT hα s hKh hKf hLv hGap hQmax hQ₁max hJprop hA hrUse hrf hCq hCq₁ h₂ h₀ hℓ hw hRw
    hd hCv hCq hCb hCp hθ hθ₁ N hN hO hK hBall hCover g X Y v b c ell σ G R κ Q Q₁ J Hcurv W
    hg hgHist hQ.contDiffOn hQ₁.contDiffOn hQf hQ₁f hP hF hX hY hv hFlow.path_rate hYX hXY
    (fun y _ t _ => (hFrame y t).2.1) (fun y _ t _ => (hFrame y t).2.2.2.2) (fun y _ t ht => hRate₁ y t ht)
    hJvel hHcurv (fun y hy t => (hFiberRange y hy t).1) (fun y hy t => (hFiberRange y hy t).2)
    hEq hRate hHistory hRead hκOff (fun y hy => hLow y (hCover hy)) (hProp Q Q₁ hQval hQ₁val) hJets hForcing
    hDisp hDet hYcap
    (fun t j hj m y => (hVcap t j hj.le m y).2.2.2.2.trans (mul_le_mul_of_nonneg_left (hWeights m) hCv))
    (fun t j hj m y => (hVcap t j hj m y).1.trans (mul_le_mul_of_nonneg_left (hWeights m) hCq))
    (fun t j hj m y => ⟨(hVcap t j hj.le m y).2.2.2.1.trans (mul_le_mul_of_nonneg_left (hWeights m) hCb),
      (hVcap t j hj.le m y).2.2.1.trans (mul_le_mul_of_nonneg_left (hWeights m) hCp)⟩)
  refine ⟨R,W,κ,hRs,hRem,hRoff,hκ,hHistory,?_,hRP,hOrth,hκOff,hMat,hReflect,hEst⟩
  intro x hx t
  rw [hRead x.1 hx.1 t x.2,hQval]
  rfl

set_option maxHeartbeats 26500000 in
theorem exists_closedProfileTransverseStage_of_sourceBudget_and_flow :
    ∃ Cg Cm : ℝ, 0 < Cg ∧ 0 < Cm ∧
    ∀ {T α ℓ w Rw Δ Jdet d a r H L θ Aforce rf H₂ H₀ Kh Lv Jprop : ℝ}
      (hT : 0 < T) (s : Icc (0:ℝ) T) (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ w) (_ : 0 < Rw)
      (_ : 0 ≤ d) (_ : 0 ≤ a) (_ : 1 ≤ r) (_ : 0 ≤ H) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 0 ≤ Aforce) (_ : 0 ≤ rf) (_ : 0 ≤ H₂) (_ : 0 ≤ H₀) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
      (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2) (N : ℕ) (_ : 0 < N) {n : ℕ} (_ : 2 ≤ n)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
      (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ),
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
      let G := meanProfileIntegrandWithin slab n b V
      let F₀ (z : SpaceTime × ℝ) := profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(U n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let rem (z : SpaceTime × ℝ) := profileLinearized old (V n) z+profileKnownForce n (b z.1) V₀ z+
        (⟪b z.1,(V n z).fst⟫ • (profileAngleDerivative (V₀ 1) z).fst,0)
      let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G ((z.1,X (z.1,z.2.1)),z.2.2)
      let Kf := 1+H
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
      ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set (Space × ℝ))) →
      (∀ (t : I) j, j < N → ∀ m,
        let u (y : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet direction (α*g t)⁻¹ F j t m y.val
        MemLp u 2 (transverseWeightedLabelAngleMeasure ℓ w Rw) ∧
          lpNorm u 2 (transverseWeightedLabelAngleMeasure ℓ w Rw) ≤ H₂*weight m Aforce rf ∧
        MemLp u ∞ (transverseLabelAngleMeasure ℓ) ∧ lpNorm u ∞ (transverseLabelAngleMeasure ℓ) ≤ H₀*weight m Aforce rf) →
      (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
      (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ d*weight k a r) →
      let Kjet (k : ℕ) := H*profileTimeFactor L k
      ProfileTotalJetBound T (velocityJacobian X) N 0 a r Kjet →
      ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 a r Kjet →
      ProfileTotalJetBound T (v ∘ flowLift X) N 0 a r Kjet →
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
  obtain ⟨Cg,Cm,hCg,hCm,hBuild⟩ := exists_closedProfileTransverseStage_of_sourceBudget_and_flow_with_reflection
  refine ⟨Cg,Cm,hCg,hCm,?_⟩
  intro T α ℓ w Rw Δ Jdet d a r H L θ Aforce rf H₂ H₀ Kh Lv Jprop hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁
    hAf hrf h₂ h₀ hKh hLv hJprop hGap N hN n hn O K hO hK hBall hCover X Y v b c m₀ hm₀ ell σ M U g
    p I slab interior Ω D direction R₀ e grad old V V₀ G F₀ rem F Kf hFlow hX hY hv hc hb hell hσ hInv hPhase
    hMom hGrad hCurv hFamily hOff hZero hPol hMean hg hgHist hProp hF hForce hDisp hDet hYj Kjet hDX hDY hVel
    Hq rGram Ci Lp Qcap Icap Pcap Bcap Acap ρ cost Cq Cq₁ Cp Cb Cv A rUse coercivity Amax Kbase D₀ K₀ CP radius Hb sMix Fb HW A' R' loss HJ Rout
  obtain ⟨R,W,κ,hRs,hRem,hRoff,hκ,hHistory,hFrame,hRP,hOrth,hκOff,hMat,_,hEst⟩ :=
    hBuild hT s hα hℓ hw hRw hd ha hr hH hL hθ hθ₁ hAf hrf h₂ h₀ hKh hLv hJprop hGap
      N hN hn hO hK hBall hCover X Y v b c hm₀ ell σ M U g
      hFlow hX hY hv hc hb hell hσ hInv hPhase hMom hGrad hCurv hFamily hOff hZero hPol hMean hg hgHist hProp
      hF hForce hDisp hDet hYj hDX hDY hVel
  exact ⟨R,W,κ,hRs,hRem,hRoff,hκ,hHistory,hFrame,hRP,hOrth,hκOff,hMat,hEst⟩

end ChaplyginBlowup.Acoustic
