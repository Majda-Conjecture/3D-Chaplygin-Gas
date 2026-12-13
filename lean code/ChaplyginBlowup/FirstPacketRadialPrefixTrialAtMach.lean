import ChaplyginBlowup.FirstPacketPreparedTrialFromSpatialHessian
import ChaplyginBlowup.FirstPacketClosedPhaseResidualAtMach
import ChaplyginBlowup.FirstPacketSelectedTrialPayments

/-! Select the trial constants and common correction radius and use the
actual first-packet residual bounds on the original finite prefix. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray Sobolev TimeSobolev Newton EulerPacketMovingFrame Helmholtz
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 38000000 in
/-- Fix the two Newton exponents before the radial tolerance, solver cost,
parent seed constants and truncation order are chosen. -/
theorem exists_first_packet_radial_prefix_trial_exponents
    {Cinv κ₀ Qmax : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {Rm L Cf Cw Ch ε C η : ℝ},
      0 < Rm → 1 ≤ L → 0 ≤ Cf → 0 ≤ Cw → 0 ≤ Ch →
      0 < ε → 0 ≤ C → ε^(4/3:ℝ) ≤ Qmax → 0 < η → η < 1/8 → κ₀ ≤ η →
    ∀ Bparent : ℝ, ∃ D : ℝ, Bparent ≤ D ∧ 1 ≤ D ∧
    ∀ E : ℝ, 1 ≤ E → ∀ (N : ℕ), 6 ≤ N → ∀ Cprofile : ℝ,
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let Tseed := 6*X^(-(498:ℝ))/μ
      let Gparent := 1+(1+Rm)*Real.log (X^L)
      let K := Real.exp (Cf*Gparent)
      let ℓ := Real.exp (-8*z)
      let Pparent := Real.exp (D*Gparent)
      let Rprev := μ⁻¹*X^(9034:ℕ)
      let Rmean := max Rprev (Pparent^45)
      let freq := outerLayerFrequency z 0
      let Yquarter := Real.exp (z^(3/2:ℝ)/4)
      let P₀ := 4*max (Pparent^2) (Real.exp (E*z))
      ∀ (hT : 0 < T), T ≤ Tseed → 1+T+T⁻¹ ≤ Pparent →
      ∃ (Rcorr : ℝ) (hRcorr : 1 ≤ Rcorr), max (max Rprev Rmean) (max T 1) ≤ Rcorr ∧
        Rcorr ≤ P₀^276 ∧
      ∀ {U : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)) (hμ : 0 < μ) (hf : 1 ≤ freq),
        ray.data.Θ ≤ 4*X^2 → ray.data.hchild = outerShearSize z 1 →
        FirstOuterSeedState true T Tseed (X^L) Rprev Gparent bParent u (Cw*Gparent) →
        U ≤ Cprofile*z →
        FirstOuterRayPreparedNewtonRadialAtCost (u := u) ray hμ N b (by omega) Rmean U freq hf
          Pparent P₀ Yquarter ε →
        FirstOuterRayPreparedNewtonTrialFromHessian (u := u) ray hμ N b (by omega) Rmean U freq hf
          Pparent P₀ Yquarter ε X z Ch η Cinv κ₀ Qmax C Rcorr Bphys γ hRcorr bLin := by
  let B := 16+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)
  have hB : 1 ≤ B := by
    have nonneg := Real.log_nonneg (le_max_left (1:ℝ) preparedPacketClosedGraphDerivativeConstant)
    dsimp only [B]
    linarith only [nonneg]
  let constants := exists_first_packet_trial_from_radial_physical_graph (Qmax := Qmax) hi hk₀ bLin b hLin hb
  have core := constants.choose_spec.choose_spec
  refine Exists.intro constants.choose (Exists.intro constants.choose_spec.choose ⟨core.1,core.2.1,?_⟩)
  intro Rm L Cf Cw Ch ε C η hRm hL hCf hCw hCh hε hC hQmax hη hη₈ hκ Bparent
  have scalar := exists_first_packet_trial_payments_for_selected_parameter (Bparent := Bparent)
    (C := C) (Cinv := Cinv) (Cmass := Helmholtz.massEstimateConstant) hRm hL hB hCh hε hη
  rcases scalar with ⟨D,hBD,hD,pay⟩
  refine ⟨D,hBD,hD,?_⟩
  intro E hE N hN Cprofile
  filter_upwards [pay E hE,eventually_first_packet_closed_phase_residual_caps_at_mach N (by omega)
    (Cprofile := Cprofile) hRm hL hCf hCw] with μ prices caps
  intro X z S T Tseed Gparent K ℓ Pparent Rprev Rmean freq Yquarter P₀ hT window clock
  have atTime := prices hT window clock
  rcases atTime with ⟨⟨hf₀,hPrev,_hMean,hTwoQuarter,scale,machPay,timeQuarter,smallFreq,smallQuarter,hessTime⟩,
    hP₀,timeCap,constantCap,inverseCap,etaCap,massCap,prevRadius,meanRadius,pPaid,invTime,invEpsilon,weightCap⟩
  let radius := core.2.2 (μ := μ) (X := X) (z := z) hT hf₀ hCh hε hC hQmax hη hη₈ hκ
    ((by norm_num : (2:ℝ) ≤ 16).trans hP₀) timeCap constantCap inverseCap etaCap massCap prevRadius meanRadius
    pPaid invTime invEpsilon weightCap
  let Rcorr : ℝ := radius.choose
  have hRcorr : 1 ≤ Rcorr := radius.choose_spec.choose
  have selectedRadius := radius.choose_spec.choose_spec
  refine ⟨Rcorr,hRcorr,selectedRadius.1,selectedRadius.2.1,?_⟩
  intro U bParent u ray hμ hf hTheta hChild state hU entry
  rcases entry with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,second,cost,
    low,graphs,radial,phase⟩
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,second,cost,?_,low,graphs,radial,phase⟩
  intro Vsum Zsum hessian
  let φ (w : SpaceTime) := innerSL ℝ n₀ ((ray.maps w.1).symm w.2)
  let Q := normalizedProfileRemainderWithin (Icc (0:ℝ) T ×ˢ (univ : Set Space)) N freq⁻¹
    (fun w : SpaceTime => (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)) φ Vsum
  have physicalHessian : FirstPacketPreparedCurvature T μ X z Ch η Zsum :=
    ⟨hTwoQuarter,scale,machPay,timeQuarter,smallFreq,smallQuarter,hessTime,hessian⟩
  have residual := caps ray hPrev (le_max_left _ _) window hTheta hChild state P cost hU
    (fun t => ⟨mul_pos leading.1 (hg t).1,(hg t).2⟩)
  have prepared : FirstPacketTrialCurvatureAndResidual T μ X z Ch η Zsum φ Q := ⟨physicalHessian,residual⟩
  have meanFits : Rmean ≤ Rcorr :=
    (le_max_right Rprev Rmean).trans ((le_max_left _ _).trans selectedRadius.1)
  exact selectedRadius.2.2 N hN Zsum φ Q (graphs hRcorr meanFits) prepared
    (phase (zero_lt_one.trans_le hf).ne').2.1 low.1 (fun v hv eq => (low.2 v hv eq).2.2.2.2)
    (fun c v hc hv eq => by
      obtain ⟨D',meas,anti,nonnegative,_integrable,cover,bound⟩ := radial c v hc hv eq
      exact ⟨D',meas,anti,nonnegative,cover,bound⟩)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 38000000 in
theorem exists_first_packet_radial_prefix_trial_from_spatial_hessian
    {Rm L Cf Cw Ch Cinv κ₀ Qmax ε C η : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) (hCh : 0 ≤ Ch)
    (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀) (hε : 0 < ε) (hC : 0 ≤ C) (hQmax : ε^(4/3:ℝ) ≤ Qmax)
    (hη : 0 < η) (hη₈ : η < 1/8) (hκ : κ₀ ≤ η)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ Bparent : ℝ, ∃ D : ℝ, Bparent ≤ D ∧ 1 ≤ D ∧
    ∀ E : ℝ, 1 ≤ E → ∀ (N : ℕ), 6 ≤ N → ∀ Cprofile : ℝ,
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let Tseed := 6*X^(-(498:ℝ))/μ
      let Gparent := 1+(1+Rm)*Real.log (X^L)
      let K := Real.exp (Cf*Gparent)
      let ℓ := Real.exp (-8*z)
      let Pparent := Real.exp (D*Gparent)
      let Rprev := μ⁻¹*X^(9034:ℕ)
      let Rmean := max Rprev (Pparent^45)
      let freq := outerLayerFrequency z 0
      let Yquarter := Real.exp (z^(3/2:ℝ)/4)
      let P₀ := 4*max (Pparent^2) (Real.exp (E*z))
      ∀ (hT : 0 < T), T ≤ Tseed → 1+T+T⁻¹ ≤ Pparent →
      ∃ (Rcorr : ℝ) (hRcorr : 1 ≤ Rcorr), max (max Rprev Rmean) (max T 1) ≤ Rcorr ∧
        Rcorr ≤ P₀^276 ∧
      ∀ {U : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)) (hμ : 0 < μ) (hf : 1 ≤ freq),
        ray.data.Θ ≤ 4*X^2 → ray.data.hchild = outerShearSize z 1 →
        FirstOuterSeedState true T Tseed (X^L) Rprev Gparent bParent u (Cw*Gparent) →
        U ≤ Cprofile*z →
        FirstOuterRayPreparedNewtonRadialAtCost (u := u) ray hμ N b (by omega) Rmean U freq hf
          Pparent P₀ Yquarter ε →
        FirstOuterRayPreparedNewtonTrialFromHessian (u := u) ray hμ N b (by omega) Rmean U freq hf
          Pparent P₀ Yquarter ε X z Ch η Cinv κ₀ Qmax C Rcorr Bphys γ hRcorr bLin := by
  obtain ⟨Bphys,γ,hBphys,hγ,select⟩ :=
    exists_first_packet_radial_prefix_trial_exponents (Qmax := Qmax) hi hk₀ bLin b hLin hb
  exact ⟨Bphys,γ,hBphys,hγ,select hRm hL hCf hCw hCh hε hC hQmax hη hη₈ hκ⟩

end ChaplyginBlowup.Seed
