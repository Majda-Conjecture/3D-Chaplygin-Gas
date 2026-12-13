import ChaplyginBlowup.ManuscriptNewtonStepFromTrialGeometry

/-! The original low physical data of one Newton trial. The two residual
traces are needed here only through order `bLin + 3`. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open scoped ContDiff
open TimeSobolev Sobolev Variational Helmholtz Newton

namespace ManuscriptNewtonTrialLowGeometry

/-- The integral of the spatial supremum of the actual mass residual. -/
def massIntegral (T : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space) : ℝ :=
  ∫ t in 0..T, lpNorm (fun x => relativeMassResidual (fun z => (c z)⁻¹) v (t,x)) ⊤
    (volume : Measure Space)

/-- The zero-order inverse constant with the source's explicit coefficients. -/
def energyConstant (T d D C κ : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space) : ℝ :=
  let a := D⁻¹
  let bInv := d⁻¹
  let γ := relativeMassResidual (fun z => (c z)⁻¹) v
  let Kv : ℝ≥0 := ⟨lpNorm (velocityJacobian v) ⊤ (slabVolume T),lpNorm_nonneg⟩
  let Kγ := lpNorm γ ⊤ (slabVolume T)
  let K := 2*(Kv:ℝ)
  let M := K+Kγ
  let Kd := (Kv:ℝ)+Kγ/2
  let Rγ := massIntegral T c v
  let ell := (T/Real.pi)*Real.exp (Rγ/2)
  let J₀ := (Real.sqrt a)⁻¹*(2*(Real.sqrt T/κ*Real.exp Rγ*(1+T*Kv)*(1+T*Kd)))
  let S₀ := (2*C*((d^2)⁻¹+massEstimateConstant)*Real.sqrt T)*(D^2+1)
  S₀+(J₀+S₀*(M*Real.sqrt (a⁻¹)*((1+M*ell)*(ell/κ))))*
    (2*(Real.sqrt bInv+(Real.sqrt bInv*K*Real.sqrt T)*S₀))

end ManuscriptNewtonTrialLowGeometry

/-- Low physical witnesses on the original time slab and weight radius.
The bounds concern the solution of the actual trial's particle ODE and
the residuals computed from that trial. -/
structure ManuscriptNewtonTrialLowGeometry
    (T d D ν Cinv κ₀ Qmax ε C dLow Bphys G aWt R : ℝ) (bLin : ℕ)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace) where
  sound_range : ∀ t ∈ Icc 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ D ∧ ‖v (t,x)‖ ≤ ν*c (t,x)
  envelope : ℝ → ℝ
  envelope_measurable : Measurable envelope
  envelope_antitone : AntitoneOn envelope (Ioi 0)
  envelope_nonnegative : ∀ r, 0 ≤ envelope r
  time_derivatives : ∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ envelope ‖x‖ ∧
    ‖fderiv ℝ v (t,x) (1,0)‖ ≤ envelope ‖x‖
  space_derivatives : ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ envelope ‖x‖ ∧
    ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ envelope ‖x‖
  envelope_small :
    let r := volume.restrict (Ioi (0:ℝ))
    eLpNorm envelope 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm envelope 4 r ≤ ENNReal.ofReal ε
  X : SpaceTime → Space
  Y : SpaceTime → Space
  flow_initial : ∀ x, X (0,x) = x
  flow_rate : ∀ (t : Icc (0:ℝ) T) x,
    HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) (Icc 0 T) (t:ℝ)
  flow_inverse : ∀ t ∈ Icc (0:ℝ) T, ∀ x, X (t,Y (t,x)) = x
  coercivity : ℝ
  coercivity_lower : κ₀ ≤ coercivity
  curvature_norm : ℝ
  curvature_upper : ℝ
  curvature_norm_nonnegative : 0 ≤ curvature_norm
  curvature_upper_nonnegative : 0 ≤ curvature_upper
  curvature_norm_bound : ∀ᵐ z ∂slabVolume T, ‖jacobiCurvature (fun q => (c q)⁻¹) v z‖ ≤ curvature_norm
  curvature_upper_bound : ∀ᵐ z ∂slabVolume T, ∀ h : Space,
    ⟪effectiveJacobiCurvature (fun q => (c q)⁻¹) v z h,h⟫ ≤ curvature_upper*‖h‖^2
  derivative_mass_envelope : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
    0 < ‖z.2‖ → 2*‖velocityJacobian v z‖+|relativeMassResidual (fun q => (c q)⁻¹) v z| ≤ envelope ‖z.2‖
  mass_integral_bound : ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ 2*Real.log (Real.pi*Cinv)
  parameter : ℝ
  parameter_lower : 2 ≤ parameter
  parameter_log : Real.log parameter ≤ Bphys*G
  sound_parameter : 1+D+d⁻¹+(1-ν)⁻¹ ≤ parameter^dLow
  time_parameter : 1+T+T⁻¹ ≤ parameter^dLow
  neumann :
    let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
    ManuscriptNewtonTrialLowGeometry.energyConstant T d D C coercivity c v*
      ((cap*|aWt|/2)*Real.sqrt T/R) ≤ 1/2
  mass_envelope : ∀ t ∈ Ioo 0 T, ∀ x, ‖relativeMassResidual (fun q => (c q)⁻¹) v (t,x)‖ ≤ envelope ‖x‖
  envelope_cap : ℝ
  envelope_bounded : ∀ r ≥ 0, envelope r ≤ envelope_cap
  envelope_moment : T*(eLpNorm envelope 4 (volume.restrict (Ioi (0:ℝ)))).toReal^(4/3:ℝ) ≤ Qmax
  Γ : List Space → Trace T (HilbertSpatialL2 ℝ)
  Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)
  mass_trace : ∀ t, HasSpatialWeakDerivativesTo (bLin+3) (fun l => Γ l t)
  momentum_trace : ∀ t, HasSpatialWeakDerivativesTo (bLin+3) (fun l => Ebg l t)
  mass_representative : ∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
    (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => relativeMassResidual (fun q => (c q)⁻¹) v (t,x)
  momentum_representative : ∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
    (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian (momentumResidual (fun q => (c q)⁻¹) v) (t,x))
  residual_budget : ENNReal.ofReal (1+angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
    angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ Ebg‖)+
    eLpNorm (momentumResidual (fun q => (c q)⁻¹) v) ⊤ (slabVolume T) ≤ ENNReal.ofReal (parameter^dLow)
  flow_bound : ℝ
  flow_bound_lower : 1 ≤ flow_bound
  flow_bound_parameter : flow_bound ≤ parameter^dLow
  flow_forward_bound : ∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤
    (volume : Measure Space) ≤ ENNReal.ofReal flow_bound
  flow_inverse_bound : ∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤
    (volume : Measure Space) ≤ ENNReal.ofReal flow_bound
  effective_margin : coercivity ≤ 1-(curvature_upper*T^2/Real.pi^2)*
    Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v)
  drift :
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient aWt R z.2⟫
    let βmax := lpNorm β ⊤ (slabVolume T)
    let Cβ := lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T)
    Cinv*T*βmax+Cinv^2*T^2*Cβ ≤ coercivity/2

/-- The neighborhood premise of the correction lemma. The trial belongs
to every higher-order space, and its physical representatives agree with
its graph on the whole closed cylinder. -/
def ManuscriptNewtonTrialNeighborhood {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ : ℝ) (bLin b : ℕ)
    (base : ScaledSoundCorrectionSpace hT hf b) : Prop :=
  let E := ScaledSoundCorrectionSpace hT hf b
  let P (m : ℕ) : ScaledSoundCorrectionSpace hT hf (b+m) →L[ℝ] E :=
    lowerScaledSlabSobolevGraph (E := AcousticFibre) hT hf 2 (Nat.le_add_right b m)
  let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b
  let J := scaledSoundCorrectionConstraint hT hf b
  ∀ z : E, ‖z‖ ≤ Real.exp (-γ*G) → J z = 0 →
    (∀ m, ∃ w : ScaledSoundCorrectionSpace hT hf (b+m), P m w = z) →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace),
    ContDiff ℝ 2 c → ContDiff ℝ 2 v →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
    (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) →
    Nonempty (ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)

end ChaplyginBlowup.Acoustic
