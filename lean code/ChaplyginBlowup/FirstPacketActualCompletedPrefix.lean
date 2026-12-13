import ChaplyginBlowup.FirstPacketCompletedFromClosedParent
import ChaplyginBlowup.FirstPacketClosedDerivativeInputs
import ChaplyginBlowup.FirstPacketCylinderAtMeanRadius
import ChaplyginBlowup.FirstPacketClosedGramPropagation
import ChaplyginBlowup.FirstPacketClosedPhaseAmplitude
import ChaplyginBlowup.OuterSeedFirstRayParentReflection
import ChaplyginBlowup.SoundProfilePrimitiveLogBudget

/-! Construct the first completed prefix from the actual selected
parent and packet. The primitive logarithmic budget is explicit; all
fields and all coefficient arrays belong to this same construction. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight TimeSobolev EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 44000000 in
theorem exists_first_packet_actual_completed_prefix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) :
    ∃ ε C Cmajor : ℝ, 0 < ε ∧ 0 < C ∧ 1 ≤ Cmajor ∧
    ∀ N : ℕ, 2 ≤ N → ∃ Cder : ℝ, 0 < Cder ∧
    ∀ degree : ℕ, 101 ≤ degree →
    ∀ {μ S ℓ Tseed δ G Cw Cf C₁ Pparent Rw Xparent Ch freq Bstate Bprop Bpacket : ℝ}
      {b : ℕ} {u : Flow},
      (ray : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cf*G)) (Function.uncurry u.v)) →
      ∀ hμ : 0 < μ, 0 < ℓ → ℓ ≤ 1 → 0 ≤ Ch → 0 ≤ Cf*G → 0 ≤ δ →
      21*δ ≤ min ε 1 → 1 ≤ Rw →
      let T := S/μ
      T ≤ Tseed →
      FirstOuterSeedState true T Tseed freq Rw G b u Bstate →
      SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) u →
      SeedMachEnthalpyHessianBound Tseed μ Xparent Ch u →
      FirstOuterSeedParentInverseBudget bLin u T G Cw Cf (max C 2) C₁ Pparent →
      FirstOuterSeedClosedInverseBackground T μ Xparent Ch u →
      FirstOuterRayPacketCylinderWordClass ray (fun w => (u.ρ w.1 w.2)⁻¹) Rw Bprop Bpacket →
      ∃ (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
          (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v))
        (Φ : ℝ → Space ≃ₜ Space) (Hb rb Ab H r A L : ℝ),
        EqOn Φ ray.maps (Icc 0 T) ∧
        1 ≤ Hb ∧ 1 ≤ rb ∧ 0 ≤ Ab ∧ Real.log Hb+Real.log rb+Ab ≤ Cw*G ∧
        1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
        Real.log H+Real.log r+A+Real.log L ≤ Cder*(1+Real.log (1+T)+Cf*G+Bstate) ∧
        ∃ (F F₁ Z Z₁ : ℝ → ℝ) (geometry : PhysicalGeometryConclusion ray.data F F₁ Z Z₁)
          (hEnd : μ*T ≤ ray.data.time ray.data.H) (a : SpaceTime → Space)
          (V : ℕ → SoundProfile) (Hp rp Ap : ℝ),
          let g := geometryActivationWeight geometry hμ.le hEnd
          let amp (t : Icc (0:ℝ) T) := ray.data.amplitude*g t
          FirstOuterPacketLeadingProfilesOn ray (fun w => (u.ρ w.1 w.2)⁻¹) N a V ∧
          (∀ t, 0 < g t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) ∧
          g (leftEndpoint ray.time_pos.le) = 1 ∧
          1 ≤ Hp ∧ 1 ≤ rp ∧ 0 ≤ Ap ∧ Real.log Hp+Real.log rp+Ap ≤ Bpacket ∧
          let Rmean := max Rw (Pparent^45)
          let θ := (2*(((N+1:ℕ):ℝ)+1))⁻¹
          let Aall := A+Ap+(Ab+θ*(1+Ab))
          let rall := r*rp*(2*rb)
          let Bc := 1+Sobolev.angularFourierFactor*Hb*((2*rb)^2*
            Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15))
          let H₀ := ‖soundFibreEquiv.toContinuousLinearMap‖*(μ*Hp)
          let H₂ := (Real.sqrt Angle.period*
            (((volume : Measure Space) (Metric.closedBall 0 (Real.exp (Cf*G)*(ℓ/2))))^(1/2:ℝ)).toReal*
            (1+Real.exp (Cf*G)*(ℓ/2)/Rw)^(5/4:ℝ))*H₀
          let Peak := 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀
          let Jprop := (Real.exp (Cf*G))^2*(560*ray.data.Θ^10/ray.data.ε)
          let ΞA := 1+Aall+Real.log Pparent
          let primitives : List ℝ :=
            [T,6*(Real.exp (Cf*G))^3,H,1+H,L,rall,Peak,Bc,Pparent,Jprop,2,H₀,H₂,
              H*profileTimeFactor L (N+1)]
          let Ξ := ΞA+Real.log (1+(primitives.map abs).sum)
          let X (w : SpaceTime) := Φ w.1 w.2
          let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
          let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
          let φ (w : SpaceTime) := innerSL ℝ n₀ (Y₀ w)
          let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
          let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
          let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
          let Lmajor := finiteSoundProfileLevelMajorant Cmajor N degree
          ∃ P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
              (Metric.closedBall 0 (ℓ/2)) old φ amp leading,
            Aall ≤ P.A ∧ rall ≤ P.r ∧
            (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ Ω,
              P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
                soundStateReflect (P.mean i w.1+P.oscillation i w)) ∧
            (∀ (t : Icc (0:ℝ) T) x β, (P.oscillation 2 ((t,x),β)).snd =
              (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
                (coeff.C (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) ∧
            P.CommonCostBound (Lmajor (N-2)*Ξ) (Lmajor (N-2)*ΞA) := by
  obtain ⟨ε,C,hε,hC,base⟩ := exists_first_packet_completed_prefix_from_closed_parent basis bLin hbLin
  obtain ⟨Cmajor,hMajor,complete⟩ := base (5/4) (by norm_num) (by norm_num)
  refine ⟨ε,C,Cmajor,hε,hC,hMajor,?_⟩
  intro N hN
  obtain ⟨Cder,hCder,derivatives⟩ := exists_first_ray_closed_inverse_derivative_inputs N
  refine ⟨Cder,hCder,?_⟩
  intro degree hDegree μ S ℓ Tseed δ G Cw Cf C₁ Pparent Rw Xparent Ch freq Bstate Bprop Bpacket b u
    ray hμ hℓ hℓ₁ hCh hCfG hδ hSmall hRw T hWindow state radial hessian budget background packet
  obtain ⟨coeff,Φ,Bg,Hb,rb,Ab,same,weak,rep,hHb,hrb,hAb,costBg,highBg,run⟩ :=
    complete degree hDegree ray hCh hCfG hδ hSmall hRw hWindow state.parent.solves radial budget background
      (fun t ht x => (state.parent.parity ⟨t,ht.1,ht.2.trans hWindow⟩ x).2)
  have range (t : Icc (0:ℝ) T) (x : Space) :
      3/4 ≤ coeff.C (t,x) ∧ coeff.C (t,x) ≤ 5/4 ∧ ‖coeff.V (t,x)‖ ≤ (1/2)*coeff.C (t,x) := by
    obtain ⟨_,original,_Pc,_Pv,_equations,originalRange,_rest⟩ := background
    have ht : ((t:ℝ),x) ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space) := ⟨t.property,mem_univ x⟩
    simpa only [original.sound_eq ht,original.velocity_agree ht,coeff.sound_eq ht,coeff.velocity_agree ht]
      using originalRange t x
  obtain ⟨H,r,A,L,hH,hr,hA,hL,costDer,hV,hCtotal,hZtotal,hNormal,hInv,hDX,hDY,hVX,
      stateWords,normalWords,flowCaps,spatial⟩ :=
    derivatives ray coeff Φ same (Real.one_le_exp hCfG) hRw hWindow state.parent.solves state.weighted
      (fun t x => (range t x).2)
  obtain ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,Hp,rp,Ap,leading,hg,hg₀,hHp,hrp,hAp,costPacket,
      hH₂,hH₀,leadingWords⟩ :=
    (packet.2.2 hμ.le N (by omega)).exists_velocity_words_at_mean_radius
      (by norm_num) (zero_lt_one.trans_le hRw) (le_max_left Rw (Pparent^45)) (by positivity)
  refine ⟨coeff,Φ,Hb,rb,Ab,H,r,A,L,same,hHb,hrb,hAb,costBg,hH,hr,hA,hL,
    by simpa only [Real.log_exp] using costDer,
    F,F₁,Z,Z₁,geometry,hEnd,a,V,Hp,rp,Ap,leading,hg,hg₀,hHp,hrp,hAp,costPacket,?_⟩
  intro Rmean θ Aall rall Bc H₀ H₂ Peak Jprop ΞA primitives Ξ X Y₀ normal φ old lead Ω Lmajor
  have hθ : 0 < θ ∧ θ ≤ 1 := by
    dsimp only [θ]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (N+1)])⟩
  have hAall : 0 ≤ Aall ∧ A ≤ Aall ∧ Ap ≤ Aall ∧ Ab+θ*(1+Ab) ≤ Aall := by
    have hshift : 0 ≤ Ab+θ*(1+Ab) := add_nonneg hAb (mul_nonneg hθ.1.le (by linarith only [hAb]))
    dsimp only [Aall]
    constructor
    · positivity
    constructor
    · linarith only [hAp,hshift]
    constructor <;> linarith only [hA,hAp,hshift]
  have hrall : 1 ≤ rall ∧ r ≤ rall ∧ rp ≤ rall ∧ 2*rb ≤ rall := by
    have hrp0 : 0 ≤ rp := zero_le_one.trans hrp
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hb1 : 1 ≤ 2*rb := by linarith only [hrb]
    have hprod : 1 ≤ r*rp := one_le_mul_of_one_le_of_one_le hr hrp
    have hright : r*rp ≤ rall := le_mul_of_one_le_right (mul_nonneg hr0 hrp0) hb1
    exact ⟨hprod.trans hright,(le_mul_of_one_le_right hr0 hrp).trans hright,
      (le_mul_of_one_le_left hrp0 hr).trans hright,
      le_mul_of_one_le_left (zero_le_one.trans hb1) hprod⟩
  obtain ⟨_hTbudget,_BgBudget,_weakBudget,_repBudget,_PcBudget,_PvBudget,budgetCaps⟩ := budget
  obtain ⟨_HbBudget,_rbBudget,_AbBudget,_hHbBudget,_hrbBudget,_hAbBudget,_costBudget,
    _highBudget,hP,_timeP,_TP,_ellP,_CP,_massP,_lowerP,_velocityP,_KvP,_twoKvP,_flowP,
    jacobianPoint,_lowBudget⟩ := budgetCaps coeff.V coeff.velocity_agree
  have hn₀norm : ‖n₀‖ = 1 := by
    rw [first_outer_phase_normal_eq_axis_two]
    simp [axis,PiLp.norm_single]
  have hn₀ : n₀ ≠ 0 := norm_pos_iff.mp (by rw [hn₀norm]; exact zero_lt_one)
  obtain ⟨smoothPhase,smoothNormal,smoothAmplitude,normalNonzero,transported,
    phaseGradient,phaseMaterial,orthogonal,amplitudeEquation,amplitudeSupport⟩ :=
    leading.closed_inverse_phase_amplitude coeff Φ same hμ hℓ hℓ₁ (Real.exp_pos _).le hn₀
  obtain ⟨gPositive,gHistory,gramPropagation⟩ :=
    ray.closed_inverse_gram_propagation coeff Φ same hμ hℓ.le (Real.exp_pos _) hn₀ geometry hEnd
  obtain ⟨_curvatureAe,_oneSidedAe,curvaturePoint⟩ :=
    state.parent.solves.curvature_bounds_on_ambient_packet hWindow hessian
      coeff.C coeff.V coeff.sound_eq coeff.velocity_agree
  have hΞA : 1 ≤ ΞA ∧ 1+Aall ≤ ΞA ∧ Real.log Pparent ≤ ΞA := by
    have hpLog := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans hP)
    dsimp only [ΞA]
    constructor
    · linarith only [hAall.1,hpLog]
    constructor <;> linarith only [hAall.1,hpLog]
  obtain ⟨hΞAXi,primitiveCaps,_primitiveLogCap⟩ :=
    finiteProfilePrimitiveLogBudget (zero_le_one.trans hΞA.1) primitives
  have timeBudget (j : ℕ) (hj : j ≤ N+1) : H*profileTimeFactor L j ≤ Real.exp Ξ := by
    have ht : profileTimeFactor L j ≤ profileTimeFactor L (N+1) := by
      unfold profileTimeFactor
      exact mul_le_mul (pow_le_pow_right₀ hL hj)
        (pow_le_pow_left₀ (by positivity) (show (j.factorial:ℝ) ≤ ((N+1).factorial:ℝ) from
          Nat.cast_le.mpr (Nat.factorial_le hj)) 2) (by positivity)
        (pow_nonneg (zero_le_one.trans hL) _)
    exact (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hH)).trans
      (primitiveCaps _ (by simp [primitives]))
  have hCapsNonneg : 0 ≤ Bc ∧ 0 ≤ Peak ∧ 0 ≤ Jprop := by
    refine ⟨?_,?_,?_⟩
    · dsimp only [Bc]
      positivity [Sobolev.angularFourierFactor_pos]
    · exact (mul_nonneg leading.1.le (gPositive (leftEndpoint ray.time_pos.le)).le).trans
        (hg (leftEndpoint ray.time_pos.le)).2
    · dsimp only [Jprop]
      exact mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) ray.data.epsilon_pos.le)
  have finish := run (A := Aall) (r := rall) (H := H) (Bc := Bc) (Peak := Peak)
    hAall.1 hrall.1 (zero_le_one.trans hH) hCapsNonneg.1 hCapsNonneg.2.1
    normal (fun j => H*profileTimeFactor L j) (leftEndpoint ray.time_pos.le)
    (α := ray.data.amplitude) (ℓ := ℓ) (Δ := T) (Jdet := 6*(Real.exp (Cf*G))^3)
    (dY := H) (L := L) (θ := θ) (ρpos := rall) (Dpos := H)
    (Δinv := T) (Jinv := 6*(Real.exp (Cf*G))^3) (Kh := Ch*μ^2) (Lv := Pparent) (Jprop := Jprop)
    leading.1 hℓ (zero_le_one.trans hH) (zero_le_one.trans hL) hθ.1 hθ.2 hrall.1
    (zero_le_one.trans hH) (mul_nonneg hCh (sq_nonneg _)) ((by norm_num : (0:ℝ) ≤ 2).trans hP)
    hCapsNonneg.2.2 (by simp [leftEndpoint]) (Ol := univ) (K := Metric.closedBall 0 (ℓ/2))
    isOpen_univ Metric.isClosed_closedBall Subset.rfl (subset_univ _) hn₀
    (geometryActivationWeight geometry hμ.le hEnd)
    (fun _ => H) (fun j => H*profileTimeFactor L j) (fun _ => H)
    (fun j => H*profileTimeFactor L j) (fun _ => H) a φ (Angle.profile ℓ) hN
    (dSound := 3/4) (by norm_num)
  have finish := finish smoothNormal (fun y _ t => transported t y)
    (fun _ ht _ => False.elim (lt_asymm ht.1 ht.2))
    (fun y _ t _ => jacobianPoint t (X (t,y)))
    (fun y _ t _ q => (curvaturePoint t (X (t,y))).2 q)
    gPositive gHistory gramPropagation (fun t => (hg t).2) normalNonzero
    (fun j => ⟨zero_le_one.trans hH,
      mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) j),
      zero_le_one.trans hH,
      mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) j)⟩)
  have timeNonneg (j : ℕ) : 0 ≤ H*profileTimeFactor L j :=
    mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) j)
  have weights (m : ℕ) : weight m A r ≤ weight m Aall rall :=
    weight_le_of_parameters hAall.2.1 (zero_le_one.trans hr) hrall.2.1 m
  have finish := finish
    (hV.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun _ _ => zero_le_one.trans hH))
    (hNormal.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun j _ => timeNonneg j))
    (hCtotal.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun _ _ => zero_le_one.trans hH))
    (hInv.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 (Nat.le_succ N) (fun j _ => timeNonneg j))
    (fun t x => (flowCaps t x).2.1) (fun t x => (flowCaps t x).2.2.2)
    (fun t j hj x => ((spatial t j hj x).1).trans
      (mul_le_mul_of_nonneg_left (weights j) (zero_le_one.trans hH)))
    (fun t x => (flowCaps t x).1) (fun t x => (flowCaps t x).2.2.1)
    (fun t j hj x => ((spatial t j hj x).2).trans
      (mul_le_mul_of_nonneg_left (weights j) (zero_le_one.trans hH)))
    (hDX.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun j _ => timeNonneg j))
    (hDY.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun j _ => timeNonneg j))
    (hVX.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun j _ => timeNonneg j))
  have finish := finish
    (fun t y _ => ((range t (X (t,y))).1).trans (le_abs_self _))
    smoothPhase phaseGradient phaseMaterial orthogonal
    (hZtotal.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun _ _ => zero_le_one.trans hH))
    (fun _ => zero_le_one.trans hH) (fun j _ => timeNonneg j)
    (fun j hj t m x => (normalWords t j (hj.trans (Nat.le_succ N)) x m).trans
      (mul_le_mul_of_nonneg_left (weights (m+j)) (timeNonneg j)))
    (fun m _ => (highBg hθ.1 hθ.2 m).trans
      (mul_le_mul_of_nonneg_left
        (weight_le_of_parameters hAall.2.2.2 (by positivity : 0 ≤ 2*rb) hrall.2.2.2 m) hCapsNonneg.1))
    (fun t j hj m x => (stateWords t j (hj.trans (Nat.le_succ N)) x m).trans
      (mul_le_mul_of_nonneg_left (weights (m+j)) (zero_le_one.trans hH)))
    smoothAmplitude (Angle.profile_smooth hℓ hℓ₁) (Angle.profile_periodic hℓ hℓ₁)
    (Angle.averageOf_profile_eq_zero hℓ hℓ₁) amplitudeEquation amplitudeSupport hH₂ hH₀
  have finish := finish (by
    intro t m
    obtain ⟨hm₂,hb₂,hm₀,hb₀⟩ := leadingWords t 0 (by norm_num) m
    have hw := weight_le_of_parameters hAall.2.2.1 (zero_le_one.trans hrp) hrall.2.2.1 m
    exact ⟨hm₂,hb₂.trans (mul_le_mul_of_nonneg_left hw hH₂),
      hm₀,hb₀.trans (mul_le_mul_of_nonneg_left hw hH₀)⟩)
    (Ξ := Ξ) (ΞA := ΞA) hΞA.1 hΞAXi hΞA.2.1 hΞA.2.2 rfl
  obtain ⟨P,hPA,hPr,parity,secondSound,cost⟩ := finish
    ⟨primitiveCaps T (by simp [primitives]), primitiveCaps _ (by simp [primitives]),
      primitiveCaps _ (by simp [primitives]), primitiveCaps _ (by simp [primitives]),
      primitiveCaps _ (by simp [primitives]), primitiveCaps _ (by simp [primitives]),
      primitiveCaps _ (by simp [primitives]), primitiveCaps _ (by simp [primitives]),
      primitiveCaps _ (by simp [primitives]), primitiveCaps _ (by simp [primitives]),
      primitiveCaps _ (by simp [primitives]), primitiveCaps _ (by simp [primitives]),
      primitiveCaps _ (by simp [primitives]), primitiveCaps _ (by simp [primitives]),
      by simpa only [leftEndpoint,mul_zero,zero_div,zero_pow (by norm_num : (2:ℕ) ≠ 0),
        sub_zero,inv_one] using
          ((by norm_num : (1:ℝ) ≤ 2).trans (primitiveCaps 2 (by simp [primitives]))),
      (by norm_num : ((3:ℝ)/4)⁻¹ ≤ 2).trans (primitiveCaps 2 (by simp [primitives])),
      by rw [hn₀norm,inv_one]
         exact (by norm_num : (1:ℝ) ≤ 2).trans (primitiveCaps 2 (by simp [primitives]))⟩
    (fun j hj => ⟨timeBudget j hj,primitiveCaps _ (by simp [primitives]),
      primitiveCaps _ (by simp [primitives]),timeBudget j hj,
      primitiveCaps _ (by simp [primitives]),timeBudget j hj⟩)
    (primitiveCaps _ (by simp [primitives]))
    (primitiveCaps H₂ (by simp [primitives])) (primitiveCaps H₀ (by simp [primitives]))
  obtain ⟨oldReflect,normalReflect,flowReflect,_phaseReflect⟩ :=
    ray.closed_reflection_of_exact_seed hWindow (zero_lt_one.trans_le hRw) state n₀
  obtain ⟨amplitudeReflect,_firstProfileReflect⟩ :=
    FirstOuterPacketLeadingProfilesOn.reflection_of_exact_seed hWindow
      (zero_lt_one.trans_le hRw) state hμ hℓ hℓ₁ (Real.exp_pos _).le leading
  refine ⟨P,hPA,hPr,parity ⟨?_,normalReflect,?_,?_⟩ (Angle.profile_odd ℓ)
    (fun z hz => amplitudeReflect z.1 hz.1 z.2),secondSound,cost⟩
  case refine_1 =>
    intro z hz
    have hz' : soundSpaceReflect z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space) := ⟨hz.1,mem_univ _⟩
    simpa only [coeff.velocity_agree hz',coeff.sound_eq hz',coeff.velocity_agree hz,
      coeff.sound_eq hz,Function.uncurry_def] using oldReflect z hz
  case refine_2 =>
    intro t y
    simpa only [same t.property] using (flowReflect t y).1
  case refine_3 =>
    intro y hy
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_neg] using hy

end ChaplyginBlowup.Seed
