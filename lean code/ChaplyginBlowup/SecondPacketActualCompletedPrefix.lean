import ChaplyginBlowup.SecondPacketCompletedFromClosedParent
import ChaplyginBlowup.SecondPacketInverseCoefficientReadout
import ChaplyginBlowup.SecondPacketInverseLiteralGeometry
import ChaplyginBlowup.SoundProfilePrimitiveLogBudget

/-! Complete the second finite profile on the selected exact first
child, with the literal positive-activation packet and the same inverse. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight TimeSobolev Helmholtz EulerPacketMovingFrame

set_option maxRecDepth 18000 in
set_option maxHeartbeats 52000000 in
/-- Complete every level through (N) on the actual second window.
The radial envelope is the only external layer-comparison input here.
The primitive cost is displayed before any choice of the fast frequency. -/
theorem exists_second_packet_actual_completed_prefix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (N : ℕ) (hN : 2 ≤ N) :
    let ε := secondPacketPrefixRadialTolerance basis bLin hbLin
    ∃ C Cmajor C₀ C₁ Cder Clead : ℝ, 0 < C ∧ 1 ≤ Cmajor ∧
      1 ≤ C₀ ∧ 0 < C₁ ∧ 0 < Cder ∧ 0 < Clead ∧
    ∀ degree : ℕ, 101 ≤ degree →
    ∀ {μ z U Rold Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {absPhys timeBudget δ Rw CH : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 →
      (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext) →
      FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      ExactPhysicalPacketCurvature U absPhys timeBudget child.flow →
      timeBudget ≤ 1/2 → 0 ≤ absPhys →
      0 ≤ δ → δ ≤ annularDensityThreshold*(1/2)/4 → 21*δ ≤ min ε 1 → 1 ≤ Rw →
      μ*child.target ≤ seedTime → budget ≤ 1 →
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
      let Γ := Cnext*(outerFastScale z 2)^(7/16:ℝ)
      let J := μ*secondPacketLowCoefficientCap μ z Cnext
      let E := Real.exp (C₀*(1+Γ))
      (∀ t ∈ I, ∀ x, child.flow.ρ t (-x) = child.flow.ρ t x ∧ child.flow.v t (-x) = -child.flow.v t x) →
      SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) child.flow →
      ∀ (Bg : List Space → Trace T EnergySpace),
      (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
      (∀ t : I, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => flowSoundField child.flow (t,x)) →
      ClosedBackgroundSobolevPath hT (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) 1 →
      ClosedBackgroundSobolevPath hT (Function.uncurry child.flow.v) 0 →
      ∀ {hτ : 0 < τ} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y₀ w)) •
        u (Y₀ w) (μ*w.1)
      let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      let Jprop := (secondPacketLowCoefficientCap μ z Cnext)^2*(560*D.Θ^10/D.ε)
      ∃ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
          (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v))
        (Ψ : ℝ → Space ≃ₜ Space) (g : Trace T ℝ) (Kflow H r A L Hlead rlead Alead Hb rb Ab Kh : ℝ),
        EqOn Ψ Φ I ∧
        (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t))) ∧
        (∀ t : I, 0 < g t ∧ D.amplitude*g t ≤ Peak ∧ (t ≤ s → g t = 1)) ∧
        1 ≤ Kflow ∧ Real.log Kflow ≤ Bflow ∧
        1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
        Real.log H+Real.log r+A+Real.log L ≤ Cder*(1+Bflow+Γ) ∧
        0 ≤ Hlead ∧ 1 ≤ rlead ∧ 0 ≤ Alead ∧
        Real.log (1+Hlead)+Real.log rlead+Alead ≤ Clead*
          secondPacketLeadingLogBase Bflow Γ T (secondPacketLowCoefficientCap μ z Cnext)
            ‖τ⁻¹ • ξ‖ D.Θ D.ε ℓ ∧
        1 ≤ Hb ∧ 1 ≤ rb ∧ 0 ≤ Ab ∧ Real.log Hb+Real.log rb+Ab ≤ Γ ∧
        0 ≤ Kh ∧ Kh*(s:ℝ)^2 ≤ 1 ∧ 0 < 1-Kh*((s:ℝ)/Real.pi)^2 ∧
        let Plo := 2+(1+T+T⁻¹)+C+massEstimateConstant+2*J+Kflow+E
        let Rmean := max Rw (Plo^45)
        let θ := (2*(((N+1:ℕ):ℝ)+1))⁻¹
        let Aall := A+Alead+(Ab+θ*(1+Ab))
        let rall := r*rlead*(2*rb)
        let Bc := 1+Sobolev.angularFourierFactor*Hb*((2*rb)^2*
          Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15))
        let ΞA := 1+Aall+Real.log Plo
        let primitives : List ℝ :=
          [T,H,6*Kflow^3,1+H,L,rall,Peak,Bc,J,Jprop,(1-Kh*((s:ℝ)/Real.pi)^2)⁻¹,
            2,Hlead,H*profileTimeFactor L (N+1)]
        let Ξ := ΞA+Real.log (1+(primitives.map abs).sum)
        let X (w : SpaceTime) := Ψ w.1 w.2
        let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
        let amp (t : I) := D.amplitude*g t
        let Ω := S ×ˢ (univ : Set ℝ)
        let Lmajor := finiteSoundProfileLevelMajorant Cmajor N degree
        ∃ P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp leading,
          Aall ≤ P.A ∧ rall ≤ P.r ∧
          (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ Ω,
            P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
              soundStateReflect (P.mean i w.1+P.oscillation i w)) ∧
          (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
            (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
              (coeff.C (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) ∧
          P.CommonCostBound (Lmajor (N-2)*Ξ) (Lmajor (N-2)*ΞA) := by
  intro ε
  obtain ⟨C,Cmajor,C₀,_hε,hC,hMajor,hC₀,constructor⟩ :=
    (exists_second_packet_completed_prefix_from_closed_parent basis bLin hbLin).choose_spec
  obtain ⟨_C₀,C₁,_,hC₁,measured⟩ := exists_second_packet_parent_inverse_sobolev_cost bLin
  obtain ⟨Cder,hCder,coefficients⟩ := exists_second_packet_inverse_coefficient_readout N
  obtain ⟨Clead,hClead,leadingNorms⟩ := exists_centered_packet_leading_closed_spatial_with_log_cost
  refine ⟨C,Cmajor,C₀,C₁,Cder,Clead,hC,hMajor,hC₀,hC₁,hCder,hClead,?_⟩
  intro degree hDegree μ z U Rold Bflow Cnext seedTime absolute budget ζ activationTime absPhys timeBudget δ Rw CH child Φ
    hμ hμ₁ window center physical hTimeBudget hAbs hδ hSmall hSmall' hRw clock small
    T hT I S s ℓ τ Y₀ m₀ normal φ Γ J E parity radial Bg weak rep Pc Pv hτ hn ξ u hu D F F₁ Z Z₁ data
    a leading Peak Jprop
  obtain ⟨coeff,Ψ,Kflow,k,same,hKflow,logKflow,_gap,det,run⟩ :=
    constructor degree hDegree hμ window center physical hTimeBudget hAbs hδ hSmall hSmall' hRw
      (fun t ht x => (parity t ht x).2) radial Bg weak rep Pc Pv
  let Plo := 2+(1+T+T⁻¹)+C+massEstimateConstant+2*J+Kflow+E
  let Rmean := max Rw (Plo^45)
  have hRmean : 1 ≤ Rmean := hRw.trans (le_max_left _ _)
  obtain ⟨H,r,A,L,hH,hr,hA,hL,costDer,hV,hCtotal,hZtotal,hNormal,hInv,hDX,hDY,hVX,_hCX,
    stateWords,normalWords,move,spatial⟩ := coefficients hμ hRmean window center same coeff
  obtain ⟨Hb,rb,Ab,hHb,hrb,hAb,costBg,_low,highBg⟩ := measured hRmean window center Bg weak rep
  obtain ⟨g,Hlead,rlead,Alead,hHlead,hrlead,hAlead,costLead,gValue,gPos,gHistory,leadingWords⟩ :=
    leadingNorms hμ hRmean window center.profile_particles clock small hu data
  obtain ⟨hα,nonzeroNormal,hJprop,hPeak,peakCap,bSmooth,φSmooth,aSmooth,bOrth,transported,phaseGradient,phaseMaterial,
    amplitudeEq,support,momentum,historyVel,gram,Kh,hKh,clockKh,gapKh,historyCurv⟩ :=
    center.literal_geometry_for_closed_prefix hμ window clock small same coeff hu data g gValue
  refine ⟨coeff,Ψ,g,Kflow,H,r,A,L,Hlead,rlead,Alead,Hb,rb,Ab,Kh,same,gValue,
    fun t => ⟨gPos t,peakCap t,gHistory t⟩,hKflow,logKflow,hH,hr,hA,hL,costDer,
    hHlead,hrlead,hAlead,costLead hμ₁,hHb,hrb,hAb,costBg,hKh,clockKh,gapKh,?_⟩
  intro Plo' Rmean' θ Aall rall Bc ΞA primitives Ξ X old amp Ω Lmajor
  have hθ : 0 < θ ∧ θ ≤ 1 := by
    dsimp only [θ]
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (N+1)])⟩
  have hShift : 0 ≤ Ab+θ*(1+Ab) := by positivity [hθ.1]
  have hAall : 0 ≤ Aall ∧ A ≤ Aall ∧ Alead ≤ Aall ∧ Ab+θ*(1+Ab) ≤ Aall := by
    dsimp only [Aall]
    refine ⟨by positivity,?_,?_,?_⟩ <;> linarith only [hShift,hA,hAlead]
  have r2 : 1 ≤ 2*rb := by linarith only [hrb]
  have prod : 1 ≤ r*rlead := one_le_mul_of_one_le_of_one_le hr hrlead
  have hRprod : r*rlead ≤ rall := le_mul_of_one_le_right (zero_le_one.trans prod) r2
  have hrall : 1 ≤ rall ∧ r ≤ rall ∧ rlead ≤ rall ∧ 2*rb ≤ rall :=
    ⟨prod.trans hRprod,(le_mul_of_one_le_right (zero_le_one.trans hr) hrlead).trans hRprod,
      (le_mul_of_one_le_left (zero_le_one.trans hrlead) hr).trans hRprod,
      le_mul_of_one_le_left (zero_le_one.trans r2) prod⟩
  have hJ : 0 ≤ J := by unfold J secondPacketLowCoefficientCap; positivity
  have hPlo : 1 ≤ Plo' := by
    dsimp only [Plo']
    linarith only [hT.le,inv_nonneg.mpr hT.le,hC.le,massEstimateConstant_pos,hJ,hKflow,Real.exp_nonneg (C₀*(1+Γ))]
  have hΞA : 1 ≤ ΞA ∧ 1+Aall ≤ ΞA ∧ Real.log Plo' ≤ ΞA := by
    have hLog := Real.log_nonneg hPlo
    dsimp only [ΞA]
    exact ⟨by linarith only [hLog,hAall.1],by linarith only [hLog],by linarith only [hAall.1]⟩
  obtain ⟨hΞAXi,primitiveCaps,_primitiveLogCap⟩ :=
    finiteProfilePrimitiveLogBudget (zero_le_one.trans hΞA.1) primitives
  have timeNonneg (j : ℕ) : 0 ≤ H*profileTimeFactor L j :=
    mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) j)
  have timeBudget (j : ℕ) (hj : j ≤ N+1) : H*profileTimeFactor L j ≤ Real.exp Ξ := by
    have ht : profileTimeFactor L j ≤ profileTimeFactor L (N+1) := by
      unfold profileTimeFactor
      exact mul_le_mul (pow_le_pow_right₀ hL hj)
        (pow_le_pow_left₀ (by positivity) (show (j.factorial:ℝ) ≤ ((N+1).factorial:ℝ) from
          Nat.cast_le.mpr (Nat.factorial_le hj)) 2) (by positivity)
        (pow_nonneg (zero_le_one.trans hL) _)
    exact (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hH)).trans
      (primitiveCaps _ (by simp [primitives]))
  have hBc : 0 ≤ Bc := by dsimp only [Bc]; positivity [Sobolev.angularFourierFactor_pos]
  have hEll : 0 < ℓ := Real.exp_pos _
  have hEll₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  have hSpeed (t : I) (x : Space) : (1/2:ℝ) ≤ |coeff.C (t,x)| := by
    have ht : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have hs := (center.2.2.2.2.1 (t,x) ht).1
    rw [coeff.sound_eq ht]
    exact (show (1/2:ℝ) ≤ 1/2+2*(1/64) by norm_num).trans (hs.trans (le_abs_self _))
  have finish := run (A := Aall) (r := rall) (H := H) (Bc := Bc) (Peak := Peak)
    hAall.1 hrall.1 (zero_le_one.trans hH) hBc hPeak
    normal (fun j => H*profileTimeFactor L j) s
    (α := D.amplitude) (ℓ := ℓ) (Δ := H) (Jdet := 6*Kflow^3)
    (dY := H) (L := L) (θ := θ) (ρpos := rall) (Dpos := H)
    (Δinv := H) (Jinv := 6*Kflow^3) (Kh := Kh) (Lv := J) (Jprop := Jprop)
    hα hEll (zero_le_one.trans hH) (zero_le_one.trans hL) hθ.1 hθ.2 hrall.1 (zero_le_one.trans hH)
    hKh hJ hJprop gapKh (Ol := univ) (K := Metric.closedBall 0 (ℓ/2))
    isOpen_univ Metric.isClosed_closedBall Subset.rfl (subset_univ _) hn g
    (fun _ => H) (fun j => H*profileTimeFactor L j) (fun _ => H)
    (fun j => H*profileTimeFactor L j) (fun _ => H) a φ (Angle.profile ℓ) hN
    (dSound := 1/2) (by norm_num)
  have finish := finish bSmooth (fun y _ t => transported y t) momentum
    (fun y _ t _ => historyVel y t) (fun y _ t ht e => historyCurv y t ht e)
    gPos gHistory gram peakCap (fun w hw => (bOrth w hw).1)
    (fun j => ⟨zero_le_one.trans hH,timeNonneg j,zero_le_one.trans hH,timeNonneg j⟩)
  have weights (m : ℕ) : weight m A r ≤ weight m Aall rall :=
    weight_le_of_parameters hAall.2.1 (zero_le_one.trans hr) hrall.2.1 m
  have finish := finish
    (hV.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun _ _ => zero_le_one.trans hH))
    (hNormal.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun j _ => timeNonneg j))
    (hCtotal.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun _ _ => zero_le_one.trans hH))
    (hInv.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 (Nat.le_succ N) (fun j _ => timeNonneg j))
    (fun t x => (move t x).2) (fun t x => (det t x).2)
    (fun t j hj x => ((spatial j hj t x).1).trans
      (mul_le_mul_of_nonneg_left (weights j) (zero_le_one.trans hH)))
    (fun t x => (move t x).1) (fun t x => (det t x).1)
    (fun t j hj x => ((spatial j hj t x).2).trans
      (mul_le_mul_of_nonneg_left (weights j) (zero_le_one.trans hH)))
    (hDX.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun j _ => timeNonneg j))
    (hDY.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun j _ => timeNonneg j))
    (hVX.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun j _ => timeNonneg j))
  have finish := finish (fun t y _ => hSpeed t (X (t,y))) φSmooth phaseGradient phaseMaterial
    (fun w hw => (bOrth w (prod_mono Ioo_subset_Icc_self Subset.rfl hw)).2)
    (hZtotal.mono_weight hAall.2.1 (zero_le_one.trans hr) hrall.2.1 le_rfl (fun _ _ => zero_le_one.trans hH))
    (fun _ => zero_le_one.trans hH) (fun j _ => timeNonneg j)
    (fun j hj t m x => (normalWords t j (hj.trans (Nat.le_succ N)) x m).trans
      (mul_le_mul_of_nonneg_left (weights (m+j)) (timeNonneg j)))
    (fun m _ => (highBg hθ.1 hθ.2 m).trans
      (mul_le_mul_of_nonneg_left (weight_le_of_parameters hAall.2.2.2 (by positivity : 0 ≤ 2*rb) hrall.2.2.2 m) hBc))
    (fun t j hj m x => (stateWords t j (hj.trans (Nat.le_succ N)) x m).trans
      (mul_le_mul_of_nonneg_left (weights (m+j)) (zero_le_one.trans hH)))
    aSmooth (Angle.profile_smooth hEll hEll₁) (Angle.profile_periodic hEll hEll₁)
    (Angle.averageOf_profile_eq_zero hEll hEll₁) amplitudeEq support (H₂ := Hlead) (H₀ := Hlead) hHlead hHlead
  have finish := finish (by
    intro t m
    obtain ⟨mem₂,norm₂,mem₀,norm₀⟩ := leadingWords t m
    have w := weight_le_of_parameters hAall.2.2.1 (zero_le_one.trans hrlead) hrall.2.2.1 m
    simpa only [a,manuscript_scaledSpatialCutoff_eq] using
      And.intro mem₂ (And.intro (norm₂.trans (mul_le_mul_of_nonneg_left w hHlead))
        (And.intro mem₀ (norm₀.trans (mul_le_mul_of_nonneg_left w hHlead)))))
    (Ξ := Ξ) (ΞA := ΞA) hΞA.1 hΞAXi hΞA.2.1 hΞA.2.2 rfl
  obtain ⟨P,hPA,hPr,reflect,secondSound,cost⟩ := finish
    ⟨primitiveCaps T (by simp [primitives]),primitiveCaps H (by simp [primitives]),
      primitiveCaps (6*Kflow^3) (by simp [primitives]),primitiveCaps H (by simp [primitives]),
      primitiveCaps (6*Kflow^3) (by simp [primitives]),primitiveCaps H (by simp [primitives]),
      primitiveCaps (1+H) (by simp [primitives]),primitiveCaps L (by simp [primitives]),
      primitiveCaps rall (by simp [primitives]),primitiveCaps H (by simp [primitives]),
      primitiveCaps Peak (by simp [primitives]),primitiveCaps Bc (by simp [primitives]),
      primitiveCaps J (by simp [primitives]),primitiveCaps Jprop (by simp [primitives]),
      primitiveCaps (1-Kh*((s:ℝ)/Real.pi)^2)⁻¹ (by simp [primitives]),
      (by norm_num : ((1:ℝ)/2)⁻¹ ≤ 2).trans (primitiveCaps 2 (by simp [primitives])),
      by rw [nonzeroNormal,inv_one]; exact one_le_two.trans (primitiveCaps 2 (by simp [primitives]))⟩
    (fun j hj => ⟨timeBudget j hj,primitiveCaps _ (by simp [primitives]),
      primitiveCaps _ (by simp [primitives]),timeBudget j hj,
      primitiveCaps _ (by simp [primitives]),timeBudget j hj⟩)
    (primitiveCaps _ (by simp [primitives])) (primitiveCaps Hlead (by simp [primitives]))
    (primitiveCaps Hlead (by simp [primitives]))
  have sym := center.1.literal_second_packet_reflection hμ window parity hu D.amplitude
  have xOdd := (center.1.closed_particle_reflection hμ window parity).1
  refine ⟨P,hPA,hPr,reflect ⟨?_,?_,?_,?_⟩ (Angle.profile_odd ℓ) ?_,secondSound,cost⟩
  · rintro ⟨t,x⟩ ht
    have hx : (t,x) ∈ S := ht
    have hx' : (t,-x) ∈ S := ⟨ht.1,mem_univ _⟩
    have h := parity t ht.1 x
    change (coeff.V (t,-x),coeff.C (t,-x)) = (-coeff.V (t,x),coeff.C (t,x))
    simp only [coeff.velocity_agree hx,coeff.velocity_agree hx',coeff.sound_eq hx,coeff.sound_eq hx',
      Function.uncurry_apply_pair,h.1,h.2]
  · rintro ⟨t,x⟩ ht
    exact (sym t ht.1 x).2.1
  · intro t y
    change Ψ t (-y) = -Ψ t y
    rw [same t.property]
    exact (xOdd t t.property y).1
  · intro y hy
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_neg] using hy
  · rintro ⟨t,x⟩ ht
    exact (sym t ht.1 x).2.2

end ChaplyginBlowup.Seed
