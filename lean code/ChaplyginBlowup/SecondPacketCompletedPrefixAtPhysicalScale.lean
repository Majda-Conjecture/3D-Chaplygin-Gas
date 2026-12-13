import ChaplyginBlowup.SecondPacketCompletedPrefixCost
import ChaplyginBlowup.SecondPacketPhysicalPrefixScales

/-! The complete measured second prefix, with its actual mean radius
and uniform logarithmic cost on the physical second window. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight TimeSobolev Helmholtz EulerPacketMovingFrame

set_option maxRecDepth 17700 in
set_option maxHeartbeats 46000000 in
theorem exists_second_packet_completed_prefix_at_physical_scale
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (N : ℕ) (hN : 2 ≤ N) (degree : ℕ) (hDegree : 101 ≤ degree)
    (Cflow Cnext CH : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) :
    let ε := secondPacketPrefixRadialTolerance basis bLin hbLin
    ∃ Ecap : ℝ, 0 < Ecap ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ U Rold Bflow seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {absPhys timeBudget δ Rw : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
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
      μ*child.target = (activationTime:ℝ) → T ≤ μ⁻¹ → Bflow ≤ Cflow*(1+z^2) →
      (∀ t ∈ I, ∀ x, child.flow.ρ t (-x) = child.flow.ρ t x ∧ child.flow.v t (-x) = -child.flow.v t x) →
      SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) child.flow →
      ∀ (Bg : List Space → Trace T EnergySpace),
      (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
      (∀ t : I, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => flowSoundField child.flow (t,x)) →
      ClosedBackgroundSobolevPath hT (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) 1 →
      ClosedBackgroundSobolevPath hT (Function.uncurry child.flow.v) 0 →
      ∀ {hτ : 0 < τ} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      (∀ t ∈ Icc 0 τ, ‖u 0 t‖ ≤ (secondPacketHistoryLabelCap μ z Cnext CH)^34) →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      D.s₀⁻¹ ≤ 2*secondPacketHistoryLabelCap μ z Cnext CH →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y₀ w)) •
        u (Y₀ w) (μ*w.1)
      let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      ∃ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
          (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v))
        (Ψ : ℝ → Space ≃ₜ Space) (g : Trace T ℝ) (Rmean Ucost Ugrad : ℝ),
        EqOn Ψ Φ I ∧ Rw ≤ Rmean ∧ Rmean ≤ max Rw (Real.exp (45*Ecap*z^2)) ∧
        1 ≤ Ugrad ∧ Ugrad ≤ Ucost ∧ Ucost ≤ Ecap*z^2 ∧
        Peak ≤ Real.exp Ucost ∧
        (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t)) ∧
          0 < g t ∧ D.amplitude*g t ≤ Peak ∧ (t ≤ s → g t = 1)) ∧
        let X (w : SpaceTime) := Ψ w.1 w.2
        let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
        let amp (t : I) := D.amplitude*g t
        let Ω := S ×ˢ (univ : Set ℝ)
        ∃ P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp leading,
          (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ Ω,
            P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
              soundStateReflect (P.mean i w.1+P.oscillation i w)) ∧
          (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
            (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
              (coeff.C (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) ∧
          P.CommonCostBound Ucost Ugrad := by
  intro ε
  obtain ⟨C,Cmajor,C₀,C₁,Cder,Clead,hC,hMajor,hC₀,hC₁,hCder,hClead,make⟩ :=
    exists_second_packet_actual_completed_prefix basis bLin hbLin N hN
  obtain ⟨B,hB,physicalCost⟩ := eventually_second_packet_physical_prefix_scales
    C₀ C Cflow Cnext CH (zero_le_one.trans hC₀) hC.le hFlow hNext
  obtain ⟨M,hM,combineCost⟩ := second_packet_completed_prefix_log_cost N C₁ hC₁.le
  let Lmajor := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
  have hMajor₁ : 1 ≤ Lmajor := one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2)
  let A₀ := (1+Cder+Clead+Cnext)*B
  have hA₀ : 1 ≤ A₀ := by
    unfold A₀
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hCder,hClead,hNext]) hB
  let Ecap := Lmajor*(1+M)*A₀
  have hEcap : 0 < Ecap := by unfold Ecap; positivity [zero_lt_one.trans_le hMajor₁,zero_lt_one.trans_le hA₀]
  refine ⟨Ecap,hEcap,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),physicalCost] with z hz pay
  intro μ U Rold Bflow seedTime absolute budget ζ activationTime absPhys timeBudget δ Rw child Φ
    hμ hμ₁ mach window center physical hTimeBudget hAbs hδ hSmall hSmall' hRw clock small
    T hT I S s ℓ τ Y₀ m₀ normal φ clockZero time flowCost
    parity radial Bg weak rep Pc Pv hτ hn ξ u hu past D F F₁ Z Z₁ geom dsInv a leading Peak
  obtain ⟨coeff,Ψ,g,Kflow,H,r,A,L,Hlead,rlead,Alead,Hb,rb,Ab,Kh,same,gRead,gCaps,hKflow,logKflow,
    hH,hr,hA,hL,der,hHlead,hrlead,hAlead,lead,hHb,hrb,hAb,bg,hKh,clockKh,_gapKh,made⟩ :=
    make degree hDegree hμ hμ₁ window center physical hTimeBudget hAbs hδ hSmall hSmall' hRw clock small
      parity radial Bg weak rep Pc Pv hu geom
  let Γ := Cnext*(outerFastScale z 2)^(7/16:ℝ)
  let J := μ*secondPacketLowCoefficientCap μ z Cnext
  let E := Real.exp (C₀*(1+Γ))
  let Plo := 2+(1+T+T⁻¹)+C+massEstimateConstant+2*J+Kflow+E
  let Rmean := max Rw (Plo^45)
  let θ := (2*(((N+1:ℕ):ℝ)+1))⁻¹
  let Aall := A+Alead+(Ab+θ*(1+Ab))
  let rall := r*rlead*(2*rb)
  let Bc := 1+Sobolev.angularFourierFactor*Hb*((2*rb)^2*
    Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15))
  let ΞA := 1+Aall+Real.log Plo
  let InvGap := (1-Kh*((s:ℝ)/Real.pi)^2)⁻¹
  let Jprop := (secondPacketLowCoefficientCap μ z Cnext)^2*(560*D.Θ^10/D.ε)
  let primitives : List ℝ :=
    [T,H,6*Kflow^3,1+H,L,rall,Peak,Bc,J,Jprop,InvGap,2,Hlead,H*profileTimeFactor L (N+1)]
  let Ξ := ΞA+Real.log (1+(primitives.map abs).sum)
  obtain ⟨low,hPlo,logPlo,leadBase,prims⟩ :=
    pay hμ hμ₁ mach window center clockZero time flowCost Kflow hKflow logKflow hu past geom dsInv clockKh
  have hzz : 1 ≤ z^2 := one_le_pow₀ hz
  have capG : 1+Bflow+Γ ≤ B*z^2 := low
  have capBg : Γ ≤ B*z^2 := by
    have base : 0 ≤ Bflow := (Real.log_nonneg hKflow).trans logKflow
    linarith only [capG,base]
  have oneA : 1 ≤ A₀*z^2 := one_le_mul_of_one_le_of_one_le hA₀ hzz
  have baseLe : B ≤ A₀ := le_mul_of_one_le_left (zero_le_one.trans hB) (by linarith only [hNext,hCder,hClead])
  have coeffLe (c : ℝ) (hc : c ≤ 1+Cder+Clead+Cnext) : c*(B*z^2) ≤ A₀*z^2 := by
    unfold A₀
    exact (mul_le_mul_of_nonneg_right hc (mul_nonneg (zero_le_one.trans hB) (sq_nonneg z))).trans_eq (by ring)
  have widen (x : ℝ) (hx : |x| ≤ Real.exp (B*z^2)) : |x| ≤ Real.exp (A₀*z^2) :=
    hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right baseLe (sq_nonneg z)))
  have hΞ : ΞA ≤ Ξ ∧ Ξ ≤ M*(A₀*z^2) :=
    combineCost (B := A₀*z^2) oneA hH hr hA hL hHlead hrlead hAlead hHb hrb hAb hPlo
      (der.trans ((mul_le_mul_of_nonneg_left capG hCder.le).trans (coeffLe Cder (by linarith only [hClead,hNext]))))
      (lead.trans ((mul_le_mul_of_nonneg_left leadBase hClead.le).trans (coeffLe Clead (by linarith only [hCder,hNext]))))
      (bg.trans (capBg.trans (mul_le_mul_of_nonneg_right baseLe (sq_nonneg z))))
      (logPlo.trans (mul_le_mul_of_nonneg_right baseLe (sq_nonneg z)))
      (fun x hx => widen x (prims x hx))
  have xiA : 1 ≤ ΞA := by
    have pos : 0 ≤ Aall := by dsimp only [Aall]; positivity [show 0 ≤ θ by unfold θ; positivity]
    dsimp only [ΞA]
    linarith only [pos,Real.log_nonneg hPlo]
  have peakPrice : Peak ≤ Real.exp (Lmajor*Ξ) := by
    obtain ⟨_,caps,_⟩ := finiteProfilePrimitiveLogBudget (zero_le_one.trans xiA) primitives
    exact (caps Peak (by simp [primitives])).trans (Real.exp_le_exp.mpr
      (le_mul_of_one_le_left (zero_le_one.trans (xiA.trans hΞ.1)) hMajor₁))
  have Ubound : Lmajor*Ξ ≤ Ecap*z^2 := calc
    _ ≤ Lmajor*(M*(A₀*z^2)) := mul_le_mul_of_nonneg_left hΞ.2 (zero_le_one.trans hMajor₁)
    _ ≤ Lmajor*((1+M)*(A₀*z^2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans oneA)) (zero_le_one.trans hMajor₁)
    _ = _ := by unfold Ecap; ring
  have PloPower : Plo^45 ≤ Real.exp (45*Ecap*z^2) := by
    have leE : B ≤ Ecap := baseLe.trans <| calc
      A₀ ≤ (1+M)*A₀ := le_mul_of_one_le_left (zero_le_one.trans hA₀) (by linarith only [hM])
      _ ≤ Ecap := by
        unfold Ecap
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (by linarith only [hM]) (zero_le_one.trans hA₀)) hMajor₁
    have ppos : 0 < Plo := zero_lt_one.trans_le hPlo
    rw [← Real.exp_log ppos,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num only [Nat.cast_ofNat]
    nlinarith only [logPlo,mul_le_mul_of_nonneg_right leE (sq_nonneg z)]
  obtain ⟨P,_,_,reflect,sound,cost⟩ := made
  exact ⟨coeff,Ψ,g,Rmean,Lmajor*Ξ,Lmajor*ΞA,same,le_max_left _ _,
    max_le_max le_rfl PloPower,one_le_mul_of_one_le_of_one_le hMajor₁ xiA,
    mul_le_mul_of_nonneg_left hΞ.1 (zero_le_one.trans hMajor₁),Ubound,peakPrice,
    fun t => ⟨gRead t,gCaps t⟩,P,reflect,sound,cost⟩

end ChaplyginBlowup.Seed
