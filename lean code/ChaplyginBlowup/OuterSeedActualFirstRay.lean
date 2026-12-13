import ChaplyginBlowup.OuterSeedScheduledExactFirstCenter
import ChaplyginBlowup.OuterSeedFirstClosedRayGeometry
import ChaplyginBlowup.OuterSeedExactSlowParticlePaths
import ChaplyginBlowup.OuterExactSeedWeightedStateFromGraph

/-! Choose the first slow time window from the actual seed and solve its
first moving-frame comparison on that seed's own closed particle flow. -/

noncomputable section

open Set Filter InnerProductSpace
open EulerContinuousTimeIntegral EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev

/-- The original correction and closed parent data retained for the
first packet on this same exact seed. -/
structure FirstOuterSeedParentData (T freq R G : ℝ) (b : ℕ) (u : Flow) : Prop where
  solves : SolvesOn u T
  smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹))
    (Icc 0 T ×ˢ (univ : Set Space))
  parity : ∀ (t : Icc 0 T) x, u.ρ t (-x) = u.ρ t x ∧ u.v t (-x) = -u.v t x
  graph : ∃ (N : ℕ) (U : SpaceTime → SoundState), 2 ≤ N ∧ Nonempty (ExactSeedNewtonGraph T freq R G N b U u)

/-- The closed weighted state can retain its original exact correction
and closed parent data for use after the first ray is selected. -/
def FirstOuterSeedState (retainGraph : Bool) (T Tseed freq R G : ℝ) (b : ℕ) (u : Flow) (B : ℝ) : Prop :=
  match retainGraph with
  | false => WeightedSeedStateClass u T (5/4) R B
  | true => WeightedSeedStateClass u T (5/4) R B ∧ FirstOuterSeedParentData Tseed freq R G b u

theorem FirstOuterSeedState.weighted {retainGraph : Bool} {T Tseed freq R G B : ℝ} {b : ℕ} {u : Flow}
    (h : FirstOuterSeedState retainGraph T Tseed freq R G b u B) :
    WeightedSeedStateClass u T (5/4) R B := by
  cases retainGraph
  · exact h
  · exact h.1

theorem FirstOuterSeedState.parent {T Tseed freq R G B : ℝ} {b : ℕ} {u : Flow}
    (h : FirstOuterSeedState true T Tseed freq R G b u B) :
    FirstOuterSeedParentData Tseed freq R G b u :=
  h.2

/-- The first ray, its normalization and the closed particle flow all
refer to the specified exact zeroth layer. -/
def FirstOuterRayOnExactSeed (μ X Rm L Cflow Gbase : ℝ)
    (old : ExactOuterLayer μ (X^(1/4:ℝ)) 0) : Prop :=
  let z := X^(1/4:ℝ)
  let S := outerSlowWidth z 0+6*outerSlowWidth z 1
  let I := Icc (0:ℝ) S
  let ℓ := Real.exp (-8*z)
  let w (y : SpaceTime) := μ⁻¹ • old.flow.v (y.1/μ) y.2
  let G := 1+(1+Rm)*Real.log (X^L)
  ∃ (hS₀ : 0 ≤ S) (Φ : ℝ → Space ≃ₜ Space) (A : SmoothTimeField I Space Space) (P : Space → Trace S Space),
    let Xp (y : SpaceTime) := Φ y.1 y.2
    ContDiff ℝ ∞ P ∧
    (∀ x, P x = (ContinuousLinearMap.const ℝ I) x+integral S hS₀ (A.superposition (P x))) ∧
    (∀ (t : I) x, A.field t x = w (t,x)) ∧ (∀ x (t : I), P x t = Xp (t,x)) ∧
    (∀ x, Xp (0,x) = x) ∧ ClosedSlabFlowRegularity S Xp w ∧
    (∀ t : I, ∀ x, ‖velocityJacobian Xp (t,x)‖ ≤ Real.exp (Cflow*G) ∧
      ‖inverseFlowJacobian Xp (t,x)‖ ≤ Real.exp (Cflow*G)) ∧
    ∃ D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ),
      (D.center:Space) = 0 ∧
      D.M = (fun (ξ : Metric.closedBall (0:Space) ℓ) t => velocityJacobian w (flowLift Xp (t,ξ))) ∧
      D.r = (fun (ξ : Metric.closedBall (0:Space) ℓ) t => transportedPhaseCovector Xp
        (EulerPacketCrossProduct.cross (axis 0) (axis 1)) (t,ξ)) ∧
      (∀ ξ, D.w ξ 0 = axis 1) ∧
      D.t₀ = 0 ∧ D.S = I ∧ D.targetTime = outerSlowWidth z 0 ∧ D.time D.H = S ∧
      D.δ = ℓ ∧ D.hchild = outerShearSize z 1 ∧ D.σ = Real.sqrt ((X^2)⁻¹) ∧
      D.ε = (X^500)⁻¹ ∧ D.y = X⁻¹ ∧ D.Θ ≤ 4*X^2 ∧ D.a = 1 ∧ D.G = Gbase ∧
      1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1 ∧
      |D.nextCoupling/D.a-1| ≤ 22*(X^4)⁻¹ ∧ D.nextTilt*X^2 ∈ Icc (1/2) 2 ∧
      ∃ F F₁ Z Z₁, PhysicalGeometryConclusion D F F₁ Z Z₁

private theorem inv_mach_le_exp_seed_scale
    {μ Rm L : ℝ} (hμ : 0 < μ) (hProd : 0 < Rm*L) :
    let X := μ^(-1/(Rm*L))
    1 ≤ X → 0 ≤ L →
    μ⁻¹ ≤ Real.exp (1+(1+Rm)*Real.log (X^L)) := by
  intro X hX hL
  have hXp := zero_lt_one.trans_le hX
  have hfp := Real.rpow_pos_of_pos hXp L
  have hLog := Real.log_nonneg (Real.one_le_rpow hX hL)
  have hEq : μ⁻¹ = (X^L)^Rm := calc
    _ = μ^(-1:ℝ) := (Real.rpow_neg_one μ).symm
    _ = X^(L*Rm) := by
      dsimp only [X]
      rw [← Real.rpow_mul hμ.le]
      congr 1
      rw [mul_comm L Rm,div_mul_cancel₀ _ hProd.ne']
    _ = _ := Real.rpow_mul hXp.le L Rm
  rw [hEq,Real.rpow_def_of_pos hfp]
  exact Real.exp_le_exp.mpr (by nlinarith only [hLog])

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 25000000 in
/-- The first ray geometry is available for the actual selected seed at every
sufficiently small positive Mach number, with its original initial and
background margins. The threshold pays the label cost before choosing the
particular Mach number. -/
theorem exists_exact_seed_with_actual_first_outer_ray_and_weighted_state
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Gbase Cweighted : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 1 ≤ Gbase ∧ 0 < Cweighted ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/(Rm*L))
        let T := 6*X^(-(498:ℝ))/μ
        let z := X^(1/4:ℝ)
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let G := 1+(1+Rm)*Real.log (X^L)
        let R := μ⁻¹*X^(9034:ℕ)
        0 < μ ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ (X^(1/4:ℝ)) 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound T μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound T μ X Ch old.flow ∧
          SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) old.flow ∧
          FirstOuterRayOnExactSeed μ X Rm L Cflow Gbase old ∧
          S/μ < T ∧ 1 ≤ R ∧ 1 ≤ G ∧ Real.log (1+S/μ) ≤ 7*G ∧
          FirstOuterSeedState retainGraph (S/μ) T (X^L) R G b old.flow (Cweighted*G) ∧
          ContDiffOn ℝ ∞ (fun w : SpaceTime => (old.flow.v w.1 w.2,(old.flow.ρ w.1 w.2)⁻¹))
            (Icc 0 (S/μ) ×ˢ (univ : Set Space)) := by
  intro Rm
  obtain ⟨Cstate,hCstate,particle⟩ := exists_exactSeed_slow_particle_paths_of_newtonGraph
  obtain ⟨Cweighted,hCweighted,weighted⟩ := exists_weighted_seed_state_of_exact_newton_graph
  obtain ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,Cflow,Gbase,hN,hL,hCq,hInit,hState,hCenter,hCh,
    hCflow,hGbase,hProd,hFreq,hMargin,select⟩ :=
    exists_exact_seed_at_manuscript_mach_with_first_ray_schedule basis hs hη hδ q bLin b hsq hLin hb hq
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Gbase,Cweighted,hL,hInit,hState,hCh,hCflow,hGbase,hCweighted,?_⟩
  let C := Cstate+Cflow+1
  let e := ⌈C*(1+Rm)*L⌉₊
  have hRm : 0 ≤ Rm := by
    have hs₀ := (by norm_num : (0:ℝ) ≤ 5/2).trans hs.le
    dsimp only [Rm]
    positivity
  have hP : 0 < Rm*L := (by norm_num : (0:ℝ) < 1506).trans hProd
  have hb₆ : 6 ≤ b := by omega
  have hNsc : 0 ≤ neighborStabilityConstant :=
    (by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge
  have stages := select (256*(1000000*neighborStabilityConstant)) (Real.exp C) e (by positivity)
  have grow := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hP)
  have large := grow.eventually (eventually_ge_atTop (12000:ℝ))
  filter_upwards [stages,large] with μ h hLarge
  rcases h with ⟨hμ,window,paid,actual⟩
  let X := μ^(-1/(Rm*L))
  let freq := X^L
  let T := 6*X^(-(498:ℝ))/μ
  let G := 1+(1+Rm)*Real.log freq
  let z := X^(1/4:ℝ)
  let S := outerSlowWidth z 0+6*outerSlowWidth z 1
  have hx : 16 ≤ X := window.1
  have hx₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 16).trans hx
  have hLog : 0 ≤ Real.log freq := Real.log_nonneg (Real.one_le_rpow hx₁ (zero_le_one.trans hL))
  have hMul := mul_nonneg hRm hLog
  have hG : 1 ≤ G := by dsimp only [G]; nlinarith only [hLog,hMul]
  have hLogG : Real.log freq ≤ G := by dsimp only [G]; nlinarith only [hMul]
  have hWindow : 0 < S/μ ∧ S/μ < T := window.physical_window hμ
  have hS := (div_pos_iff_of_pos_right hμ).mp hWindow.1
  have hMach : μ⁻¹ ≤ Real.exp G := inv_mach_le_exp_seed_scale hμ hP hx₁ (zero_le_one.trans hL)
  rcases actual with ⟨U,f,Y,ζ,hT,hApprox,hSol,hPay,hSmooth,hFSmooth,hDensity,hOdd,hError,hTime,hRep,hWeak,
    hPoint,hL2,hInitial,hBounds,hCenterData,hHessian,hRadial,⟨old,he,hSeed⟩,⟨graph,hdLow,hCap⟩⟩
  subst f
  obtain ⟨Φ,A,P,hPath,hEq,hField,hAt,hReg,hZero,hBudget⟩ :=
    particle graph hb₆ hG hLogG hS hμ hWindow.2.le hMach hdLow hCap hFSmooth hS.le
  let Xp (y : SpaceTime) := Φ y.1 y.2
  let H := Real.exp (C*G)
  have hLabel : H ≤ Real.exp C*X^e := firstSeedRay_label_bound_of_log_scale hx₁ C Rm L le_rfl
  have ray := exact_seed_first_closed_ray_geometry hμ hN hGbase hMargin window old hSeed U
    hCenterData paid (Real.exp_nonneg _) hLabel Xp A P hS.le hPath hEq hField hAt hReg (hZero 0)
    (fun t ht x _ => (hBudget ⟨t,ht⟩ x).2.2)
  obtain ⟨D,hD₀,hM,hr,hU₀,hTime₀,hI,hTarget,hEnd,hδ',hChild,hσ,hε,hy,hΘ,ha,hGb,_,hSmall,hRay⟩ := ray
  obtain ⟨F,F₁,Z,Z₁,geometry⟩ := hRay
  have hy' : D.y⁻¹ = X := by rw [hy,inv_inv]
  have hTilt : D.σ^2*X^2 ≤ 2 := by
    have hp : 0 < X^2 := pow_pos (zero_lt_one.trans_le hx₁) _
    rw [hσ,Real.sq_sqrt (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
    norm_num
  have next := Ray.PhysicalGeometryConclusion.frame_renewal_at_physical_target geometry (x := X) hLarge hy'.ge hTilt hSmall
  have renewal : |D.nextCoupling/D.a-1| ≤ 22*(X^4)⁻¹ ∧ D.nextTilt*X^2 ∈ Icc (1/2) 2 := by
    constructor
    · simpa only [next.1] using next.2.2.1
    · simpa only [next.2.1,hy'] using next.2.2.2
  have hTime : Real.log (1+S/μ) ≤ 7*G := by
    have hDecay : X^(-(498:ℝ)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hx₁
      norm_num
    have hTmax : T ≤ 6*Real.exp G := calc
      _ = 6*(X^(-(498:ℝ)))*μ⁻¹ := by dsimp only [T]; rw [div_eq_mul_inv]
      _ ≤ 6*1*Real.exp G :=
        mul_le_mul (mul_le_mul_of_nonneg_left hDecay (by norm_num))
          hMach (inv_nonneg.mpr hμ.le) (by norm_num)
      _ = _ := by ring
    have hExp : 1 ≤ Real.exp G := Real.one_le_exp (zero_le_one.trans hG)
    have hLe : 1+S/μ ≤ 7*Real.exp G := by linarith only [hTmax,hExp,hWindow.2]
    have h7 : Real.log 7 ≤ 6 := by nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7)]
    refine (Real.log_le_log (by linarith only [hWindow.1]) hLe).trans ?_
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    linarith only [h7,hG]
  have hWeighted := (weighted hG hLogG (by omega) graph hFSmooth).restrict_time hWindow.2.le
  have hSmoothWindow := hFSmooth.mono (prod_mono (Icc_subset_Icc_right hWindow.2.le) Subset.rfl)
  have hParent : FirstOuterSeedParentData T freq (μ⁻¹*X^(9034:ℕ)) G b old.flow :=
    ⟨hSol,hFSmooth,hOdd,N,U,hN,⟨graph⟩⟩
  have hState : FirstOuterSeedState retainGraph (S/μ) T freq (μ⁻¹*X^(9034:ℕ)) G b old.flow (Cweighted*G) := by
    cases retainGraph
    · exact hWeighted
    · exact ⟨hWeighted,hParent⟩
  refine ⟨hμ,hLarge,old,hSeed,hInitial,hBounds,hHessian,hRadial,?_,hWindow.2,
    graph.entry.radius_lower,hG,hTime,hState,hSmoothWindow⟩
  exact ⟨hS.le,Φ,A,P,hPath,hEq,hField,hAt,hZero,hReg,
    fun t x => ⟨(hBudget t x).1,(hBudget t x).2.1⟩,
    D,hD₀,hM,hr,hU₀,hTime₀,hI,hTarget,hEnd,hδ',hChild,hσ,hε,hy,hΘ,ha,hGb,hSmall,renewal.1,renewal.2,F,F₁,Z,Z₁,geometry⟩

/-- The first-ray interface with the initial and background margins. -/
theorem exists_exact_seed_with_actual_first_outer_ray
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Gbase : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 1 ≤ Gbase ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/(Rm*L))
        let T := 6*X^(-(498:ℝ))/μ
        0 < μ ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ (X^(1/4:ℝ)) 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound T μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound T μ X Ch old.flow ∧
          SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) old.flow ∧
          FirstOuterRayOnExactSeed μ X Rm L Cflow Gbase old := by
  intro Rm
  have entries := exists_exact_seed_with_actual_first_outer_ray_and_weighted_state
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases entries with ⟨L,Dinit,Kstate,Ch,Cflow,Gbase,Cweighted,hL,hInit,hState,hCh,hFlow,hBase,_,hRay⟩
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Gbase,hL,hInit,hState,hCh,hFlow,hBase,hRay.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHessian,hRadial,ray,_,_,_,_,_,_⟩
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHessian,hRadial,ray⟩

end ChaplyginBlowup.Seed
