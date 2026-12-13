import ChaplyginBlowup.SecondPacketCompletedPrefixAtPhysicalScale
import ChaplyginBlowup.SecondPacketClosedPhaseTimeJets
import ChaplyginBlowup.SoundProfilePrefixDerivativeClassWidening
import ChaplyginBlowup.SoundProfileCylinderBoundsCongruence

/-! Keep the verified second profiles while aligning the extra finite
parent and phase arrays required by the exact packet correction. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 17500 in
set_option maxHeartbeats 30000000 in
theorem exists_second_packet_prefix_correction_coefficients :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ Rmean : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space},
    0 < μ → 1 ≤ Rmean → ∀ (window : FirstChildOnNextPacketWindow child U R Bflow Cnext),
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    let T := child.nextPacketStop
    let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (w : SpaceTime) := Ψ w.1 w.2
    let Y₀ (w : SpaceTime) := (Φ w.1).symm w.2
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint m₀
    let φ (w : SpaceTime) := innerSL ℝ m₀ (Y₀ w)
    let Γ := Cnext*(outerFastScale z 2)^(7/16:ℝ)
    EqOn Ψ Φ I →
    ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
      (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
    let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
    let ψ (w : SpaceTime) := -⟪normal w,coeff.V w⟫_ℝ
    ∀ {N : ℕ} {K : Set Space} {amp : I → ℝ} {lead : SoundProfile} {Ucost Ugrad : ℝ}
      (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal K old φ amp lead),
    P.CommonCostBound Ucost Ugrad →
    ∃ (H A r : ℝ) (Q : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal K old φ amp lead),
      1 ≤ H ∧ 0 ≤ A ∧ 1 ≤ r ∧ Real.log H+A+Real.log r ≤ C*(1+Γ) ∧
      Q.mean = P.mean ∧ Q.oscillation = P.oscillation ∧
      Q.meanCap = P.meanCap ∧ Q.oscillationCap = P.oscillationCap ∧
      Q.CommonCostBound (max Ucost (Real.log r)) (max Ugrad (1+A)) ∧
      ContDiffOn ℝ ∞ old S ∧ ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ normal S ∧ ContDiffOn ℝ ∞ ψ S ∧
      (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) ∧
      EqOn (fun w => fderivWithin ℝ φ S w (1,0)) ψ S ∧
      EqOn (fun w => soundJetResidual (old w) (fderivWithin ℝ old S w)) 0 S ∧
      (∀ (t : I) y, φ (t,X (t,y)) = (innerSL ℝ m₀) y) ∧
      ProfileTotalJetBound T normal 2 0 Q.A Q.r (fun _ => H) ∧
      ProfileTotalJetBound T ψ 2 0 Q.A Q.r (fun _ => H) ∧
      ClosedProfileCylinderBounds T (5/4) Rmean Q.A Q.r 3 (fun _ => 1)
        ((fun w => old w-((0,1):SoundState)) ∘ Prod.fst) (fun _ => H) ∧
      (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖profileSlabTimeWordJet transverseLabelAngleAxis 1
        (profileSoundFibre (old ∘ Prod.fst)) j t m x‖ ≤ H*weight (m+j) Q.A Q.r) ∧
      ∀ (t : I) j, j ≤ 2 → ∀ m x, ‖orderedWordJet transverseLabelAngleAxis
        (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ H*weight (m+j) Q.A Q.r := by
  obtain ⟨Cphase,hCphase,phase⟩ := exists_second_packet_phase_time_jet_cost
  obtain ⟨Cparent,hCparent,parent⟩ := exists_second_packet_measured_parent_words 3
  let C := Cphase+Cparent+2*Real.log 2
  have hLogTwo := Real.log_nonneg one_le_two
  refine ⟨C,by unfold C; linarith only [hCphase,hCparent,hLogTwo],?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ Rmean activationTime child Φ Ψ hμ hR window center
    T hT I S X Y₀ m₀ normal φ Γ same coeff old ψ N K amp lead Ucost Ugrad P hCost
  let v := Function.uncurry child.flow.v
  let c (w : SpaceTime) := (child.flow.ρ w.1 w.2)⁻¹
  let old₀ (w : SpaceTime) : SoundState := (v w,c w)
  let ψ₀ (w : SpaceTime) := -⟪normal w,v w⟫_ℝ
  obtain ⟨Hφ,rφ,Aφ,hHφ,hrφ,hAφ,costφ,φSmooth,nSmooth,ψSmooth,gradφ,dtφ,_vJet,nJet,ψJet⟩ :=
    phase hμ hR window center
  obtain ⟨Hp,rp,Ap,hHp,hrp,hAp,costP,words,_wJet,_cJet,_pJet⟩ := parent hR window center
  have oldEq : EqOn old old₀ S := fun w hw => Prod.ext (coeff.velocity_agree hw) (coeff.sound_eq hw)
  have ψEq : EqOn ψ ψ₀ S := fun w hw => by simp only [ψ,ψ₀,coeff.velocity_agree hw,v]
  have oldSmooth : ContDiffOn ℝ ∞ old S := coeff.velocity_closed.prodMk coeff.sound_closed
  have originalSmooth := window.2.2.2.2.2.2.2.1
  have residual (w : SpaceTime) (hw : w ∈ S) :
      soundJetResidual (old w) (fderivWithin ℝ old S w) = 0 := by
    rw [oldEq hw,fderivWithin_congr' oldEq hw]
    exact soundJetResidualWithin_zero_of_exact_parent hT le_rfl window.2.2.2.2.2.2.1 originalSmooth hw
  let H := 2*Hp*Hφ
  let A := Ap+Aφ
  let r := rp*(2*rφ)
  have hh20 : 1 ≤ 2*Hp := one_le_mul_of_one_le_of_one_le one_le_two hHp
  have hr20 : 1 ≤ 2*rφ := one_le_mul_of_one_le_of_one_le one_le_two hrφ
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hh20 hHφ
  have hA : 0 ≤ A := add_nonneg hAp hAφ
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hrp hr20
  have pay : Real.log H+A+Real.log r ≤ C*(1+Γ) := by
    have hΓ : 0 ≤ Γ := by
      have all := center.1
      obtain ⟨_,_,_,_,_,_,_,_,_,classData,_⟩ := all
      obtain ⟨D,ρ,a,hD,hρ,ha,cost,_,_⟩ := classData Rmean hR
      exact (add_nonneg (add_nonneg (Real.log_nonneg hD) (Real.log_nonneg hρ)) ha).trans cost
    dsimp only [H,A,r,C]
    rw [Real.log_mul (by positivity : 2*Hp ≠ 0) (by positivity : Hφ ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : Hp ≠ 0),
      Real.log_mul (by positivity : rp ≠ 0) (by positivity : 2*rφ ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : rφ ≠ 0)]
    nlinarith only [costP,costφ,mul_nonneg hLogTwo hΓ]
  obtain ⟨Q,qMean,qOsc,qMCap,qOCap,qA,qr,qCost⟩ := P.exists_same_profiles_with_derivative_class hCost A r
  have upAφ : Aφ ≤ Q.A := (le_add_of_nonneg_left hAp).trans (qA ▸ le_max_right _ _)
  have upAp : Ap ≤ Q.A := (le_add_of_nonneg_right hAφ).trans (qA ▸ le_max_right _ _)
  have upRp : rp ≤ Q.r :=
    (le_mul_of_one_le_right (zero_le_one.trans hrp) hr20).trans (qr ▸ le_max_right _ _)
  have upRφ₂ : 2*rφ ≤ Q.r :=
    (le_mul_of_one_le_left (zero_le_one.trans hr20) hrp).trans (qr ▸ le_max_right _ _)
  have upRφ : rφ ≤ Q.r := (show rφ ≤ 2*rφ by linarith only [hrφ]).trans upRφ₂
  have fullCap : Hp+1 ≤ H := (by linarith only [hHp] : Hp+1 ≤ 2*Hp).trans
    (le_mul_of_one_le_right (zero_le_one.trans hh20) hHφ)
  have parentCap : Hp ≤ H := (le_add_of_nonneg_right zero_le_one).trans fullCap
  have phaseCap : Hφ ≤ H := le_mul_of_one_le_left (zero_le_one.trans hHφ) hh20
  have phiWeight (m : ℕ) := weight_le_of_parameters upAφ (by positivity : 0 ≤ 2*rφ) upRφ₂ m
  have oldWeight (m : ℕ) := weight_le_of_parameters upAp (zero_le_one.trans hrp) upRp m
  have hP0 : 0 ≤ Hp := zero_le_one.trans hHp
  have hφ0 : 0 ≤ Hφ := zero_le_one.trans hHφ
  have parentBounds : ClosedProfileCylinderBounds T (5/4) Rmean Ap rp 3 (fun _ => 1)
      ((fun w => old w-((0,1):SoundState)) ∘ Prod.fst) (fun _ => Hp) := by
    have h : ClosedProfileCylinderBounds T (5/4) Rmean Ap rp 3 (fun _ => 1)
        ((fun w => old₀ w-((0,1):SoundState)) ∘ Prod.fst) (fun _ => Hp) := by
      intro t j hj m
      obtain ⟨⟨m₂,b₂⟩,m₀,b₀⟩ :=
        (show ParentSoundCylinderWords T (5/4) Rmean Ap rp Hp 3 old₀ from words) t j hj m
      simpa only [inv_one] using And.intro m₂ (And.intro b₂ (And.intro m₀ b₀))
    exact h.congr_closed (fun w hw => congrArg (fun W => W-((0,1):SoundState)) (oldEq hw.1))
  have parentUp : ClosedProfileCylinderBounds T (5/4) Rmean Q.A Q.r 3 (fun _ => 1)
      ((fun w => old w-((0,1):SoundState)) ∘ Prod.fst) (fun _ => H) := by
    intro t j hj m
    obtain ⟨m₂,b₂,m₀,b₀⟩ := parentBounds t j hj m
    have pay := mul_le_mul parentCap (oldWeight (m+j)) (by unfold weight; positivity) (zero_le_one.trans hH)
    exact ⟨m₂,b₂.trans pay,m₀,b₀.trans pay⟩
  have hTψ : ContDiffOn ℝ ∞ ψ S := ψSmooth.congr ψEq
  have phaseTime : EqOn (fun w => fderivWithin ℝ φ S w (1,0)) ψ S :=
    fun _ hw => (dtφ hw).trans (ψEq hw).symm
  have phiLabel (t : I) (y : Space) : φ (t,X (t,y)) = (innerSL ℝ m₀) y := by
    have sx : Ψ t y = Φ t y := congrArg (fun p : Space ≃ₜ Space => p y) (same t.property)
    exact congrArg (innerSL ℝ m₀) ((congrArg (fun x => (Φ t).symm x) sx).trans ((Φ t).symm_apply_apply y))
  have growJet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SpaceTime → F}
      (h : ProfileTotalJetBound T f 2 0 Aφ rφ (fun _ => Hφ)) :
      ProfileTotalJetBound T f 2 0 Q.A Q.r (fun _ => H) := by
    intro t j hj x m
    refine (h t j hj x m).trans (mul_le_mul phaseCap ?_ (by unfold weight; positivity) (zero_le_one.trans hH))
    exact weight_le_of_parameters upAφ (zero_le_one.trans hrφ) upRφ _
  refine ⟨H,A,r,Q,hH,hA,hr,pay,qMean,qOsc,qMCap,qOCap,by rwa [max_eq_right hr] at qCost,
    oldSmooth,φSmooth,nSmooth,hTψ,gradφ,phaseTime,residual,phiLabel,
    growJet nJet,growJet (ψJet.congr_closed ψEq),parentUp,?_,?_⟩
  · intro t j hj m x
    have eq := profileSlabTimeWordJet_congr_closed
      (show EqOn (profileSoundFibre (old ∘ Prod.fst)) (profileSoundFibre (old₀ ∘ Prod.fst))
        (I ×ˢ (univ : Set (Space × ℝ))) from fun w hw =>
          congrArg soundFibreEquiv (oldEq ⟨hw.1,mem_univ _⟩)) 1 t j m
    rw [eq]
    have b := (show ParentSoundCylinderWords T (5/4) Rmean Ap rp Hp 3 old₀ from words).full_state_pointwise
      hT hrp originalSmooth t j (hj.trans (by decide)) m x
    have cap := mul_le_mul fullCap (oldWeight (m+j)) (by unfold weight; positivity) (zero_le_one.trans hH)
    exact (by simpa only [profileSlabTimeWordJet,one_smul] using b :
      ‖profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre (old₀ ∘ Prod.fst)) j t m x‖ ≤ _).trans cap
  · intro t j hj m x
    have b := nJet.labelAngleLift hT (zero_le_one.trans hrφ) (fun _ => hφ0) nSmooth t j hj x m
    change ‖orderedWordJet transverseLabelAngleAxis
      (fun y : Space × ℝ => iteratedDerivWithin j (fun s => normal (s,y.1)) (Icc 0 T) t) x m‖ ≤ _
    exact (by simpa only [Nat.add_zero] using b :
      ‖orderedWordJet transverseLabelAngleAxis
        (fun y : Space × ℝ => iteratedDerivWithin j (fun s => normal (s,y.1)) (Icc 0 T) t) x m‖ ≤ _).trans
      (mul_le_mul phaseCap (phiWeight (m+j)) (by unfold weight; positivity) (zero_le_one.trans hH))

end ChaplyginBlowup.Seed
