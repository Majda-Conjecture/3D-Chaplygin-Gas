import ChaplyginBlowup.SecondPacketCompletedPrefixAtPhysicalScale
import ChaplyginBlowup.FirstChildClosedBackgroundPathsOnNextWindow
import ChaplyginBlowup.SecondPacketParentReflection

/-! Instantiate the finite second preparation on the selected exact
first child. Its weighted paths, parity, geometry and leading history
are read from the same certificate and the same amplitude family. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight TimeSobolev Helmholtz EulerPacketMovingFrame

set_option maxRecDepth 18000 in
set_option maxHeartbeats 43000000 in
theorem exists_second_packet_completed_prefix_on_selected_child
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (N : ℕ) (hN : 2 ≤ N) (degree : ℕ) (hDegree : 101 ≤ degree)
    (Cflow Cnext CH : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) :
    let ε := secondPacketPrefixRadialTolerance basis bLin hbLin
    ∃ Ecap : ℝ, 0 < Ecap ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ absPhys timeBudget δ Rw : ℝ}
      {child : ExactOuterLayer μ z 1} {old₀ : ExactOuterLayer μ z 0} {Φ : ℝ → Space ≃ₜ Space}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst K (Function.uncurry old₀.flow.v)} {hμ : 0 < μ}
      {freq Rmean U Pparent P₀ Yquarter εfirst X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
      {q b₀ b Nfirst : ℕ} {hFreq : 1 ≤ freq} {hRold : 1 ≤ Rold} {hb : 6 ≤ b},
      (cert : IsFirstPacketExactOuterChild ray hμ hFreq hRold q b₀ b hb Nfirst Rmean U Pparent P₀
        Yquarter εfirst X Ch εsolver Csolver Bphys γ Cq Dq child) →
      μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
      ray.data.targetTime = outerSlowWidth z 0 → Sslow ≤ 1 → Sslow ≤ seedTime →
      Bflow ≤ Cflow*(1+z^2) →
      (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext) →
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      ExactPhysicalPacketCurvature (Sslow/μ) absPhys timeBudget child.flow →
      timeBudget ≤ 1/2 → 0 ≤ absPhys → budget ≤ 1 →
      0 ≤ δ → δ ≤ annularDensityThreshold*(1/2)/4 → 21*δ ≤ min ε 1 → 1 ≤ Rw →
      SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal δ) child.flow →
      SecondPacketActualGeometryWithHistory child Φ Cnext CH →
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
      ∃ (hτ : 0 < τ) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u ∧
      (∀ t ∈ Icc 0 τ, ‖u 0 t‖ ≤ (secondPacketHistoryLabelCap μ z Cnext CH)^34) ∧
      ∃ (D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)) (F F₁ Z Z₁ : ℝ → ℝ),
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ ∧
      D.s₀⁻¹ ≤ 2*secondPacketHistoryLabelCap μ z Cnext CH ∧
      (∀ label t, t ∈ Icc 0 D.t₀ → ‖D.r label t‖*‖D.w label t‖ ≤ Real.exp (-(z^4)/32)*D.targetSize) ∧
      (∀ label t, t ∈ Icc 0 1 → D.size label t ≤ Real.exp (-(z^4)/32)*D.targetSize) ∧
      (∀ label t, t ∈ Icc 0 (D.time D.H) → ‖D.r label t‖*‖D.w label t‖ ≤ (64*Real.exp 6+1)*D.targetSize) ∧
      0 < D.amplitude ∧ Real.log D.amplitude ≤ -(z^4)/32 ∧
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
  obtain ⟨Ecap,hEcap,complete⟩ := exists_second_packet_completed_prefix_at_physical_scale basis bLin hbLin
    N hN degree hDegree Cflow Cnext CH hFlow hNext
  refine ⟨Ecap,hEcap,?_⟩
  filter_upwards [complete,eventually_second_packet_actual_relative_size_with_history Cnext CH hNext]
    with z make relative
  intro μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ absPhys timeBudget δ Rw
    child old₀ Φ ray hμ freq Rmean U Pparent P₀ Yquarter εfirst X Ch εsolver Csolver Bphys γ Cq Dq
    q b₀ b Nfirst hFreq hRold hb cert hμ₁ mach target timeSeed clockSeed flowCost
    window center physical timeBudgetBound absPhysPos small hδ threshold δsmall hRw radial history
    T hT I S s ℓ τ Y₀ m₀ normal φ
  have tSeed : μ*T ≤ Sslow := by
    rw [mul_comm]
    exact (le_div_iff₀ hμ).mp window.2.2.2.2.2.1.le
  have time : T ≤ μ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hμ).mpr (by simpa only [mul_comm] using tSeed.trans timeSeed)
  have clockZero : μ*child.target = outerSlowWidth z 0 := by
    rw [cert.1,target]
    field_simp
  have clock : μ*child.target ≤ seedTime :=
    (mul_le_mul_of_nonneg_left s.property.2 hμ.le).trans (tSeed.trans clockSeed)
  obtain ⟨Bg,weak,rep,⟨Pc⟩,⟨Pv⟩⟩ := cert.closed_background_paths_on_next_window window
  have parity := cert.closed_second_packet_parent_parity window
  obtain ⟨hτ,hn,ξ,u,hu,past,D,F,F₁,Z,Z₁,geom,dsInv,oldSize,earlySize,peakSize,positive,decay⟩ :=
    relative hμ mach window center.1 history
  have oldAmplitude (t : ℝ) (ht : t ∈ Icc 0 τ) := past 0 t ht
  refine ⟨hτ,hn,ξ,u,hu,oldAmplitude,D,F,F₁,Z,Z₁,geom,dsInv,oldSize,earlySize,peakSize,positive,decay,?_⟩
  exact make hμ hμ₁ mach window center physical timeBudgetBound absPhysPos hδ threshold δsmall hRw
    clock small clockZero time flowCost parity radial Bg weak rep Pc Pv hu oldAmplitude geom dsInv

end ChaplyginBlowup.Seed
