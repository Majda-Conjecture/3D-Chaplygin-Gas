import ChaplyginBlowup.SoundProfileCompletedFromSpatialLeadingWithCost
import ChaplyginBlowup.FirstPacketSelectedSeedInverseBackground
import ChaplyginBlowup.FirstPacketActualParentRadialInputs
import ChaplyginBlowup.FirstPacketActualParentFlow

/-! Discharge the closed mean-inverse inputs of the finite-profile
constructor using the same actual exact parent, radial envelope and ray.
The remaining finite geometry and profile-cost inputs stay explicit. -/

noncomputable section
open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev DerivativeWeight Variational Helmholtz EulerLinearDuhamel
local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
theorem exists_first_packet_completed_prefix_from_closed_parent
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ aWt : ℝ, 0 ≤ aWt → |aWt| ≤ (3:ℝ)/2 →
    ∃ Cmajor : ℝ, 1 ≤ Cmajor ∧ ∀ degree : ℕ, 101 ≤ degree →
    ∀ {μ Sslow ℓray Tseed δ G Cw Cf C₁ Pparent Rw Xparent Ch : ℝ} {f : Flow},
      (ray : FirstOuterRayPhysicalFlow μ Sslow ℓray (Real.exp (Cf*G)) (Function.uncurry f.v)) →
      0 ≤ Ch → 0 ≤ Cf*G → 0 ≤ δ → 21*δ ≤ min ε 1 → 1 ≤ Rw →
      let T := Sslow/μ
      T ≤ Tseed → SolvesOn f Tseed → SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) f →
      FirstOuterSeedParentInverseBudget bLin f T G Cw Cf (max C 2) C₁ Pparent →
      FirstOuterSeedClosedInverseBackground T μ Xparent Ch f →
      (∀ t ∈ Icc 0 T, ∀ x, f.v t (-x) = -f.v t x) →
      ∃ (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
          (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (Function.uncurry f.v))
        (Φ : ℝ → Space ≃ₜ Space) (Bg : List Space → Trace T EnergySpace)
        (Hb rb Ab : ℝ),
        EqOn Φ ray.maps (Icc 0 T) ∧
        (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) ∧
        (∀ t : Icc (0:ℝ) T, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => energyPairMap (coeff.C (t,x)-1,coeff.V (t,x))) ∧
        1 ≤ Hb ∧ 1 ≤ rb ∧ 0 ≤ Ab ∧ Real.log Hb+Real.log rb+Ab ≤ Cw*G ∧
        (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
          let E := (2*rb)^2*Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15)
          ∀ m, manuscriptBackgroundSobolevNorm m Bg 0 0 ≤
            (1+Sobolev.angularFourierFactor*Hb*E)*weight m (Ab+θ*(1+Ab)) (2*rb)) ∧
        let hT := ray.time_pos
        let c' := coeff.C
        let v' := coeff.V
        let X (w : SpaceTime) := Φ w.1 w.2
        let Y (w : SpaceTime) := (Φ w.1).symm w.2
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
        let Plo := Pparent
        let R := max Rw (Pparent^45)
        ∀ {A r H Bc Peak : ℝ}, 0 ≤ A → 1 ≤ r → 0 ≤ H → 0 ≤ Bc → 0 ≤ Peak →
        ∀ (normal : SpaceTime → Space) (Bphase : ℕ → ℝ)
        (s : I) {α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop : ℝ}
        (_ : 0 < α) (_ : 0 < ℓ) (_ : 0 ≤ dY) (_ : 0 ≤ L) (_ : 0 < θ) (_ : θ ≤ 1)
        (_ : 1 ≤ ρpos) (_ : 0 ≤ Dpos) (_ : 0 ≤ Kh) (_ : 0 ≤ Lv) (_ : 0 ≤ Jprop)
        (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2)
        {Ol K : Set Space} (_ : IsOpen Ol) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
        (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ Ol)
        {m₀ : Space} (hm₀ : m₀ ≠ 0) (g : Trace T ℝ) (Hv Hb Hc Hi Cz : ℕ → ℝ)
        (a₁ : SpaceTime → Space) (φ : SpaceTime → ℝ) (fAngle : ℝ → ℝ)
        {N : ℕ} (_ : 2 ≤ N) {dSound : ℝ} (_ : 0 < dSound),
        let direction := transverseLabelAngleAxis
        let R₀ := fixedTransverseFrame m₀ hm₀
        let e := chaplyginEnthalpy (fun z => (c' z)⁻¹)
        let grad (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => e (z.1,x)) z.2)
        let old (z : SpaceTime) : SoundState := (v' z,c' z)
        let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
        let Kjet (k : ℕ) := H*profileTimeFactor L k
        let amp (t : I) := α*g t
        let f (z : SpaceTime × ℝ) := fAngle z.2
        let leading (z : SpaceTime × ℝ) : SoundState := (f z • a₁ z.1,0)
        let Z (z : SpaceTime) := energyPairMap (c' z,v' z)
        let Ω := S ×ˢ (univ : Set ℝ)
        let parity (n : ℕ) (P : ClosedSoundProfilePrefix T aWt R N n X normal K old φ amp leading) :=
          ∀ i ∈ Finset.Icc 1 n, ∀ w ∈ Ω,
            P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
              soundStateReflect (P.mean i w.1+P.oscillation i w)
        let reflectBackground :=
          (∀ z ∈ S, old (soundSpaceReflect z) = soundStateReflect (old z)) ∧
          (∀ z ∈ S, normal (soundSpaceReflect z) = normal z) ∧
          (∀ (t : I) y, X (t,-y) = -X (t,y)) ∧ (∀ y ∈ K, -y ∈ K)
        ContDiffOn ℝ ∞ normal S →
        (∀ y ∈ Ol, ∀ (t : I), normal (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
        (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun z => (c' z)⁻¹) v' (t,x) = 0) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ‖velocityJacobian v' (flowLift X (t,y))‖ ≤ Lv) →
        (∀ y ∈ Ol, ∀ (t : I), t ≤ s → ∀ u, ⟪velocityJacobian grad (flowLift X (t,y)) u,u⟫ ≤ Kh*‖u‖^2) →
        (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
        (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
          (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
          (∀ x (t : I), Q₁ x t = (velocityJacobian v' (flowLift X (t,x))).comp (Q x t)) →
          ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
            (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
            ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ Jprop*g t/g l) →
        (∀ t, α*g t ≤ Peak) → (∀ z ∈ S, normal z ≠ 0) →
        (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
        ProfileTotalJetBound T v' N 0 A r Hv → ProfileTotalJetBound T normal (N+1) 0 A r Hb →
        ProfileTotalJetBound T c' (N+1) 0 A r Hc → ProfileTotalJetBound T inv N 0 A r Hi →
        (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) →
        (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
        (∀ (t : I) j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ Dpos*weight j A ρpos) →
        (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
        (∀ (t : I) (k : ℕ), 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ dY*weight k A r) →
        ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A r Kjet →
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 A r Kjet →
        ProfileTotalJetBound T (v' ∘ flowLift X) (N+1) 0 A r Kjet →
        (∀ t : I, ∀ y ∈ K, dSound ≤ |c' (t,X (t,y))|) →
        ContDiffOn ℝ ∞ φ S →
        EqOn normal (spatialGradient φ) Si → EqOn (materialDerivative v' φ) 0 Si →
        (∀ z ∈ Si, ⟪normal z,a₁ z⟫ = 0) →
        ProfileTotalJetBound T (soundFibreEquiv ∘ old) (N+1) 0 A r Cz → (∀ j, 0 ≤ Cz j) →
        (∀ j ≤ N, 0 ≤ Bphase j) →
        (∀ j ≤ N, ∀ (t : I) m x,
          ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
            Bphase j*weight (m+j) A r) →
        (∀ m, bLin+2 ≤ m → manuscriptBackgroundSobolevNorm m Bg 0 0 ≤ Bc*weight m A r) →
        (∀ (t : I) j, j ≤ N → ∀ m x,
          ‖orderedWordJet axis (profileSlabTimeSlice T Z j t) x m‖ ≤ H*weight (m+j) A r) →
        ContDiffOn ℝ ∞ a₁ S → ContDiff ℝ ∞ fAngle →
        Function.Periodic fAngle (2*Real.pi) → averageOf (2*Real.pi) fAngle = 0 →
        (∀ z ∈ Si, materialDerivative v' a₁ z = amplitudeRhs (velocityJacobian v' z) (normal z) (a₁ z)) →
        (∀ (t : I) y, y ∉ K → a₁ (t,X (t,y)) = 0) →
        ∀ {H₂ H₀ : ℝ}, 0 ≤ H₂ → 0 ≤ H₀ →
        (∀ (t : I) m,
          let J := profileSlabTimeWordJet direction (amp t)⁻¹ (fun z => fAngle z.2.2 • a₁ (z.1,z.2.1)) 0 t m
          MemLp J 2 (profileCylinderMeasure aWt R) ∧ lpNorm J 2 (profileCylinderMeasure aWt R) ≤ H₂*weight m A r ∧
          MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight m A r) →
        ∀ {Ξ ΞA : ℝ}, 1 ≤ ΞA → ΞA ≤ Ξ → 1+A ≤ ΞA → Real.log Plo ≤ ΞA →
        θ = (2*(((N+1:ℕ):ℝ)+1))⁻¹ →
        (T ≤ Real.exp Ξ ∧ Δ ≤ Real.exp Ξ ∧ Jdet ≤ Real.exp Ξ ∧ Δinv ≤ Real.exp Ξ ∧ Jinv ≤ Real.exp Ξ ∧
          dY ≤ Real.exp Ξ ∧ 1+H ≤ Real.exp Ξ ∧ L ≤ Real.exp Ξ ∧ ρpos ≤ Real.exp Ξ ∧ Dpos ≤ Real.exp Ξ ∧
          Peak ≤ Real.exp Ξ ∧ Bc ≤ Real.exp Ξ ∧ Lv ≤ Real.exp Ξ ∧ Jprop ≤ Real.exp Ξ ∧
          (1-Kh*((s:ℝ)/Real.pi)^2)⁻¹ ≤ Real.exp Ξ ∧ dSound⁻¹ ≤ Real.exp Ξ ∧ ‖m₀‖⁻¹ ≤ Real.exp Ξ) →
        (∀ j ≤ N+1, Bphase j ≤ Real.exp Ξ ∧ Cz j ≤ Real.exp Ξ ∧ Hv j ≤ Real.exp Ξ ∧
          Hb j ≤ Real.exp Ξ ∧ Hc j ≤ Real.exp Ξ ∧ Hi j ≤ Real.exp Ξ) →
        r ≤ Real.exp Ξ → H₂ ≤ Real.exp Ξ → H₀ ≤ Real.exp Ξ →
        let Lmajor := finiteSoundProfileLevelMajorant Cmajor N degree
        ∃ P : ClosedSoundProfilePrefix T aWt R N N X normal K old φ amp leading,
          A ≤ P.A ∧ r ≤ P.r ∧
          (reflectBackground → Function.Odd fAngle →
            (∀ z ∈ S, a₁ (soundSpaceReflect z) = a₁ z) → parity N P) ∧
          (∀ (t : I) (x : Space) (β : ℝ),
            (P.oscillation 2 ((t,x),β)).snd =
              (2*⟪normal (t,x),velocityJacobian v' (t,x) (a₁ (t,x))⟫/
                (c' (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) fAngle β) ∧
          P.CommonCostBound (Lmajor (N-2)*Ξ) (Lmajor (N-2)*ΞA) := by
  obtain ⟨ε,C,Cs,Cd,Ce,hε,hC,_hCs,_hCd,_hCe,complete⟩ :=
    exists_completedSoundProfilePrefix_of_spatialLeading_with_commonCost
      basis (d := 3/4) (D := 5/4) (ν := 1/2) (Cinv := 2) (κ₀ := 3/4) (Qmax := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) bLin 1 hbLin
  refine ⟨ε,C,hε,hC,fun aWt ha hAbs => ?_⟩
  obtain ⟨Cmajor,hMajor,run⟩ := complete aWt
  refine ⟨Cmajor,hMajor,?_⟩
  intro degree hDegree μ Sslow ℓray Tseed δ G Cw Cf C₁ Pparent Rw Xparent Ch f ray
    hCh hCfG hδ hSmall hRw T hWindow sol radial budget background odd
  obtain ⟨hT,coeff,⟨Pc⟩,⟨Pv⟩,equations,range,curvature,oneSided,reserve⟩ := background
  obtain ⟨_,Bg,weak,rep,_Pc,_Pv,caps⟩ := budget
  obtain ⟨Hb,rb,Ab,hHb,hrb,hAb,hCost,hHigh,hP,hTimeP,hTP,hEllP,hCP,hMassP,hLowerP,
    hVelJac,hKvP,h2KvP,hFlowP,_hJacPoint,hBgLow⟩ := caps coeff.V coeff.velocity_agree
  obtain ⟨_he,hO,hSO,Φ,same,cX,cY,joint,sX,sY,maps,ode,start,regular,_distortion,flowNorm,_jets⟩ :=
    ray.exists_inverse_flow_on_same_parent coeff
  obtain ⟨B,M,_hM,bMeas,bAnti,bNon,bCap,_bIntegrable,bTime,bSpace,bFeedback,bSmall,bMoment⟩ :=
    coeff.exact_parent_radial_inputs sol hWindow hδ radial range
  have rep' (t : Icc (0:ℝ) T) : (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (coeff.C (t,x)-1,coeff.V (t,x)) := by
    simpa only [coeff.sound_eq (show ((t:ℝ),_) ∈ Icc 0 T ×ˢ (univ : Set Space) from
      ⟨t.property,mem_univ _⟩), coeff.velocity_agree (show ((t:ℝ),_) ∈ Icc 0 T ×ˢ (univ : Set Space) from
      ⟨t.property,mem_univ _⟩),Function.uncurry_apply_pair,flowSoundField,soundPerturbation] using rep t
  refine ⟨coeff,Φ,Bg,Hb,rb,Ab,same,weak,rep',hHb,hrb,hAb,hCost,hHigh,?_⟩
  obtain ⟨Mv,Kv,Mc,Kc,globalCaps⟩ := coeff.caps
  have odd' (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : coeff.V (t,-x) = -coeff.V (t,x) := by
    simpa only [coeff.velocity_agree (show (t,_) ∈ Icc 0 T ×ˢ (univ : Set Space) from
      ⟨Ioo_subset_Icc_self ht,mem_univ _⟩),Function.uncurry_apply_pair] using odd t (Ioo_subset_Icc_self ht) x
  have κCap : (1-(Ch*μ^2)*T^2/Real.pi^2)⁻¹ ≤ Pparent :=
    (inv_anti₀ (by norm_num : (0:ℝ) < 3/4) reserve).trans hLowerP
  have feedback : ∀ᵐ w ∂(timeMeasure T).prod (volume : Measure Space),
      0 < ‖w.2‖ → 2*‖velocityJacobian coeff.V w‖ ≤ B ‖w.2‖ := by
    simpa only [← slabVolume_eq_prod] using
      (ae_slab_of_forall_interior (T := T)
        (P := fun w => 0 < ‖w.2‖ → 2*‖velocityJacobian coeff.V w‖ ≤ B ‖w.2‖)
        (fun w hw _ => (le_add_of_nonneg_right (abs_nonneg _)).trans
          (bFeedback w.1 hw.1 w.2)))
  have flowSlice {F : SpaceTime → Space}
      (hs : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set Space))) (t : Icc (0:ℝ) T) :
      ContDiff ℝ ∞ (fun x => F (t,x)) :=
    contDiffOn_univ.mp (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have sameV : Function.uncurry (fun t x => coeff.V (t,x)) = coeff.V := funext fun _ => rfl
  intro hT' c' v' X Y I S Si Plo R A r H Bc Peak hA hr hH hBc hPeak
  have finish := run degree hDegree hT reserve
    (fun t x => coeff.C (t,x)) (fun t x => coeff.V (t,x))
    (fun w : SpaceTime => Φ w.1 w.2) (fun w : SpaceTime => (Φ w.1).symm w.2)
    (Ioo (-min coeff.η (T/8)) (T+min coeff.η (T/8)) ×ˢ (univ : Set Space))
    (Ioo (-coeff.η) (T+coeff.η) ×ˢ (univ : Set Space))
    (fun t => (coeff.sound_slice t).of_le (by simp))
    (fun t => (coeff.velocity_slice t).of_le (by simp))
    coeff.sound_joint coeff.velocity_joint equations Pc Pv
    coeff.sound_cont.measurable coeff.velocity_cont.measurable
    (by norm_num : (0:ℝ) < (3/4)/2) (fun t x => coeff.lower (t,x))
    (fun t x => (globalCaps t x).2.2.1) (fun t x => (globalCaps t x).1)
    (fun t x => (globalCaps t x).2.2.2) (fun t x => (globalCaps t x).2.1)
    (fun t ht => range ⟨t,ht⟩) odd' hO (isOpen_Ioo.prod isOpen_univ) hSO
    coeff.closed_subset_collar coeff.sound_closed coeff.velocity_closed
    joint cX.measurable cY.continuousOn cY.measurable maps ode start
    (fun t _ x => ⟨(Φ t).apply_symm_apply x,(Φ t).symm_apply_apply x⟩)
    (flowSlice sX) (flowSlice sY)
    (by positivity : 0 ≤ Ch*μ^2*Xparent^1000) (by positivity : 0 ≤ Ch*μ^2)
    curvature oneSided B bMeas bAnti bNon bTime bSpace
    (fun t => ae_of_all _ (coeff.density t)) feedback
    (bSmall.trans (ENNReal.ofReal_le_ofReal (hSmall.trans (min_le_left _ _))))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Real.log_nonneg (by nlinarith only [Real.pi_gt_three] : 1 ≤ Real.pi*2)))
    (Plo := Pparent) (Pwt := Pparent) (R := max Rw (Pparent^45))
    hP hP ha hAbs (le_max_right _ _) hTP hLowerP
    ((by norm_num : (5:ℝ)/4 ≤ 2).trans hP) ((le_max_left _ _).trans hCP) hP κCap hMassP
    (hVelJac.mono fun _ h => h.1) (hVelJac.mono fun _ h => h.2)
    (by simpa only [pow_one] using hTimeP)
    (by simpa only [pow_one] using (show (5:ℝ)/4 ≤ Pparent from (by norm_num : (5:ℝ)/4 ≤ 2).trans hP))
    (by simpa only [pow_one] using hLowerP) (by simpa only [pow_one] using κCap)
    (by simpa only [pow_one,sameV] using hKvP)
    (by simpa only [pow_one] using (show C ≤ Pparent from (le_max_left _ _).trans hCP))
    (by simpa only [pow_one] using hMassP)
    (by simpa only [pow_one,sameV] using h2KvP)
    (by simpa only [pow_one] using hEllP) Bg weak rep' M (fun r _ => bCap r)
    (bMoment.trans (Real.rpow_le_one (mul_nonneg (by norm_num) hδ)
      (hSmall.trans (min_le_right _ _)) (by norm_num)))
    (by simpa only [pow_one] using hBgLow) Φ rfl rfl regular.path_rate
    (Real.one_le_exp hCfG) (by simpa only [pow_one] using hFlowP)
    (fun t => (flowNorm t).1) (fun t => (flowNorm t).2) le_rfl hA hr hH hBc hPeak
  intro normal Bphase s α ℓ Δ Jdet dY L θ ρpos Dpos Δinv Jinv Kh Lv Jprop
    hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    Ol K hOl hKclosed hBall hCover m₀ hm₀ g Hv Hb' Hc Hi Cz a₁ φ fAngle N hN dSound hdSound
    direction R₀ e grad old inv Kjet amp fAngleLift leading Z Ω parity reflectBackground
  exact finish normal Bphase s hα hℓ hdY hL hθ hθ₁ hρpos hDpos hKh hLv hJprop hGap
    hOl hKclosed hBall hCover hm₀ g Hv Hb' Hc Hi Cz a₁ φ fAngle hN hdSound regular sX sY

end ChaplyginBlowup.Seed
