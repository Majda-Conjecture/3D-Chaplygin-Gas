import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.ManuscriptNewtonFiniteResidualTraces
import ChaplyginBlowup.ClosedSoundNewtonTrialWithForce
import ChaplyginBlowup.ScaledSoundNewtonBall

/-! The low-order neighborhood hypothesis of Lemma 5.5 supplies the
geometric witnesses of each actual trial. Its high coefficients and
inhomogeneous source are constructed from that trial. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 62000000 in
/-- The physical estimate shared by the uniform and fixed-order forms. -/
abbrev ManuscriptNewtonFirstRadiusEstimate {d D ν Cinv κ₀ Qmax : ℝ}
    (bLin b : ℕ) (hb : bLin+10 ≤ b)
    (dLow Bbase Bphys γ ε C Kstep : ℝ) : Prop :=
  ∀ {T a R G freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (hG : 1 ≤ G) (hLog : Real.log freq ≤ G)
    (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hTR : T ≤ R),
  let p := zero_lt_one.trans_le hf
  let E := ScaledSoundCorrectionSpace hT.le p b
  let F := Trace T EnergySpace
  let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] E :=
    lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
  let Q (m : ℕ) : ScaledSoundSourceSpace hT.le p (b+m) →L[ℝ] F :=
    scaledSoundSourceNewtonReadout hT.le p (b+m)
  let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
  let A := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
  let B := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hR) b (by omega)
  let AL : E →L[ℝ] F := angularFourierFactor • A
  let BB : E →L[ℝ] E →L[ℝ] F := angularFourierFactor • B
  let J := scaledSoundCorrectionConstraint hT.le p b
  ∀ base : E,
  let N (z : E) := AL (base+z)+BB (base+z) (base+z)
  let Dₙ (z w : E) := AL w+BB (base+z) w+BB w (base+z)
  W base = soundTraceReflection T (W base) →
  carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (Bbase*G)) →
  ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base →
  ∀ (n : ℕ) (z : E),
  let r := iterationRadius 1 n
  let δ := radiusLoss n
  carlemanOrderNorm (r*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
  J z = 0 → carlemanOrderNorm (r*G) freq Q (N z) ≠ ⊤ →
  ∃ w : E, Dₙ z w = -N z ∧ J w = 0 ∧
    carlemanOrderNorm ((r+δ)*G) freq P w ≤ ENNReal.ofReal (Real.exp (Kstep*G*δ⁻¹^15))*
      carlemanOrderNorm (r*G) freq Q (N z)

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 62000000 in
/-- The radial allowance and low inverse constant depend only on the fixed
low data. The retained orders and high Newton budgets are chosen afterward. -/
theorem exists_manuscriptNewtonFirstRadius_of_trial_neighborhood_uniformLowConstants
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (hdLow : 1 ≤ dLow) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (b : ℕ) (hb : bLin+10 ≤ b) {Bbase Bphys γ : ℝ}, 0 ≤ Bbase → 0 ≤ γ →
      ∃ Kstep : ℝ, 0 < Kstep ∧
      ManuscriptNewtonFirstRadiusEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        bLin b hb dLow Bbase Bphys γ ε C Kstep := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptNewtonScheduledStep_of_trial_geometry_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  refine ⟨ε,C,hε,hC,?_⟩
  intro b hb Bbase Bphys γ hBbase hγ
  have hb₂ : bLin+2 ≤ b := by omega
  obtain ⟨Kstep,B,hK,_,hStep⟩ := pick b hb₂ (Bphys := Bphys) hBbase
  refine ⟨Kstep,hK,?_⟩
  unfold ManuscriptNewtonFirstRadiusEstimate
  intro T a R G freq hT hf hG hLog ha hUpper hR hTR p E F P Q W A B AL BB J
    base N Dₙ hReflect hBase hGeometry n z r δ hz hJ hFinite
  have hb₃ : 3 ≤ b := by omega
  have hTrial := exists_closedSoundNewtonTrial_with_force hT p hG hγ ha hUpper hR b n hb₃
    base z hReflect hJ hBase hz hFinite
  rcases hTrial with ⟨huNorm,hz₁,v,c,Z,V,hv,hc,hSlices,hZBase,hZ,hV,hZt,hVt,hZRep,hVRep,hRate,hLoss,
    ⟨Pc⟩,⟨Pv⟩,hParity,S,S₁,f,Fext,hNeg,hS,hS₁,hSt,hfCont,hFCont,hSrcSmooth,hForce,
    hSRep,hSrcOrder,hSrc,hSrcMeas,hSourceAE⟩
  have hTrialRep (t : Icc (0:ℝ) T) :
      (W (base+z) t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x) := by
    have h := hZRep t
    rw [hZBase] at h
    exact h
  have hzNorm := norm_scaledSoundCorrection_le_of_carlemanOrderNorm hT.le p b z hz
  have hzFinite : carlemanOrderNorm (iterationRadius 1 n*G) freq P z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
  let H (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le p (b+m)
  let lifts := @exists_orderReadouts_of_carlemanOrderNorm_ne_top E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) H
    (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (H m)))
    (iterationRadius 1 n*G) freq p P z hzFinite
  have hzLift (m : ℕ) : ∃ w : ScaledSoundCorrectionSpace hT.le p (b+m), P m w = z :=
    ⟨lifts.choose m,lifts.choose_spec m⟩
  have hSmoothC (t : Icc (0:ℝ) T) := (hSlices t).2
  have hSmoothV (t : Icc (0:ℝ) T) := (hSlices t).1
  let g := (hGeometry z hzNorm hJ hzLift c v (V 0) hc hv hSmoothC hSmoothV
    hTrialRep (hV 0) hVRep).some
  have hFsource (t : Icc (0:ℝ) T) x : Fext (t,x) = -(soundResidual v c (t,x)).1 :=
    congrArg Prod.fst (hForce t x)
  have hRange (t : Icc (0:ℝ) T) x : c (t,x) ∈ Icc d D :=
    ⟨(g.sound_range t t.property x).1,(g.sound_range t t.property x).2.1⟩
  have hTraces := exists_manuscriptNewtonResidualTraces_of_finite_budget hT hd (bLin+3) c v Fext
    hc hv hSmoothC hSmoothV (fun t => (hSrcSmooth t).2) hFsource hRange
    (V 0) (V 1) (hV 0) (hV 1) hVRep hRate (hVt 0)
    g.Γ g.Ebg g.mass_trace g.momentum_trace g.mass_representative g.momentum_representative
  rcases hTraces with ⟨Γ,Ebg,hΓ,hEbg,hΓ₀,hEbg₀,hPair⟩
  have hLow := g.residual_budget
  rw [← hPair] at hLow
  have hOdd (t : ℝ) (ht : t ∈ Icc 0 T) x : v (t,-x) = -v (t,x) :=
    (hParity ⟨t,ht⟩ x).2
  have hEven (t : ℝ) (ht : t ∈ Icc 0 T) x : c (t,-x) = c (t,x) :=
    (hParity ⟨t,ht⟩ x).1
  exact hStep hT c v Pc Pv (fun t => (hSmoothC t).continuous) hv (fun t => (hSmoothV t).continuous)
    g.sound_range hOdd hEven hc hSmoothC hSmoothV g.envelope g.envelope_measurable g.envelope_antitone
    g.envelope_nonnegative g.time_derivatives g.space_derivatives g.envelope_small g.X g.Y
    g.flow_initial g.flow_rate g.flow_inverse hf hG hLog g.coercivity_lower g.curvature_norm_nonnegative
    g.curvature_upper_nonnegative g.curvature_norm_bound g.curvature_upper_bound g.derivative_mass_envelope
    g.mass_integral_bound g.parameter_lower g.parameter_log ha hUpper hR hTR g.sound_parameter g.time_parameter
    g.neumann (V 0) (hV 0) hVRep S S₁ f Fext hS hS₁ hSt hSrcOrder hSrc hSrcMeas
    g.mass_envelope g.envelope_cap g.envelope_bounded g.envelope_moment Γ Ebg hΓ (fun t _ => hΓ₀ t)
    hLow g.flow_bound_lower g.flow_bound_parameter g.flow_forward_bound g.flow_inverse_bound
    g.effective_margin g.drift hEbg (fun t _ => hEbg₀ t) hfCont hFCont hForce
    (fun t => (hSrcSmooth t).2) hSRep hSourceAE Z V hZ hZt hV hVt hVRep hRate hLoss rfl
    n base z hBase hz₁ huNorm hNeg hZBase hTrialRep

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 62000000 in
theorem exists_manuscriptNewtonFirstRadius_of_trial_neighborhood
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin b : ℕ) (hbLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (dLow : ℝ) (hdLow : 1 ≤ dLow)
    {Bbase Bphys γ : ℝ} (hBbase : 0 ≤ Bbase) (hγ : 0 ≤ γ) :
    ∃ ε C Kstep : ℝ, 0 < ε ∧ 0 < C ∧ 0 < Kstep ∧
      ManuscriptNewtonFirstRadiusEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        bLin b hb dLow Bbase Bphys γ ε C Kstep := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptNewtonFirstRadius_of_trial_neighborhood_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  obtain ⟨Kstep,hK,step⟩ := pick b hb (Bphys := Bphys) hBbase hγ
  exact ⟨ε,C,Kstep,hε,hC,hK,step⟩

end ChaplyginBlowup.Acoustic
