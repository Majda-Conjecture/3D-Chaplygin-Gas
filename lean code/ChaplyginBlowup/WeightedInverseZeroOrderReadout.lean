import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.AcousticFiniteSoundSquareCoefficients
import ChaplyginBlowup.AcousticSoundEnergyTraceReadout
import ChaplyginBlowup.WeightedCoupledBaseEstimate
import ChaplyginBlowup.WeightedInverseOriginalSourceNorm
import ChaplyginBlowup.WeightedInverseSameSolutionOutput

/-! Initialise the physical Sobolev recursion on the selected weighted
Neumann solution using its actual energy, velocity and corrected rate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 17500000 in
/-- Read the zero-order physical norm from the actual low-energy construction.
The acoustic scalar is recovered with the sound-speed square on the same
closed-slab trace. The displacement and rate are in the original slab measure. -/
theorem exists_weightedInverseZeroOrderReadout
    {T I M K a A α κ : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hκ : 0 < κ)
    {X v : SpaceTime → Space} {c f ρ β : SpaceTime → ℝ} {G : SpaceTime → Space}
    (D D' : SlabEnergy T) (hD' : ‖D'‖ ≤ 2*‖D‖)
    (L : SlabEnergy T →L[ℝ] Trace T EnergySpace) (hL : ‖L‖ ≤ 2*I)
    (Q : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
    (J : OrdinaryJacobiSolution X v ρ β (Q D'))
    (Y : AcousticDriveSolution T hT c v f G)
    (hTotal : (jointEnergyTrace hT.le (L D) : SpaceTime → AcousticFibre) =ᵐ[
      (timeMeasure T).prod (volume : Measure Space)] fun z =>
        energyPairMap (Y.state.p z,J.velocity z+Y.state.q z))
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)))
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x) ∧ ρ (t,x) ≤ A)
    (hVol : slabVolume T ≤ ENNReal.ofReal M • slabMassMeasure T ρ)
    (mγ : AEStronglyMeasurable (relativeMassResidual ρ v) (slabVolume T))
    (hγ : ∀ᵐ z ∂slabVolume T, |relativeMassResidual ρ v z| ≤ K)
    (hRate : ‖J.kinematics.Dξ‖ ≤ (α/κ)*‖Q D'‖)
    (hDisp : ‖J.kinematics.ξ‖ ≤ α*‖J.kinematics.Dξ‖)
    {cMin cMax : ℝ} (hMin : 0 < cMin) (hMax : 0 ≤ cMax)
    (hSound : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x) ∧ |c (t,x)| ≤ cMax)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (Bg : List Space → Trace T EnergySpace)
    (hBg : ∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t))
    (hBg₀ : ∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    {aᵥ R Cρ : ℝ} {fext : SpaceTime → ℝ} {Fext : SpaceTime → Space}
    (hcMeas : Measurable c)
    (hρCap : ∀ᵐ z ∂labelSlabMeasure T, |(c z)⁻¹| ≤ Cρ)
    (src : List Space → TimeL2 T EnergySpace)
    (hDrive : (D : SpaceTime → AcousticFibre) =ᵐ[labelSlabMeasure T] fun z =>
      energyPairMap ((c z)⁻¹^2*(conjugatingWeight aᵥ R z.2*fext z),conjugatingWeight aᵥ R z.2 • Fext z))
    (hSrc : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
      energyPairMap (conjugatingWeight aᵥ R x*fext (t,x),conjugatingWeight aᵥ R x • Fext (t,x))) :
    let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    let Csound := 1+(cMax^2+1)*‖P₀‖
    let Ctrace := 1+2*((A/a)*‖acousticVectorL2‖)
    let Ckin := Real.sqrt M*(1+K*α+(Real.pi/T)*α)*(α/κ)
    ∃ top : PhysicalInverseSpatialReadout J Y 0,
      top.sobolevSize 0 ≤ Csound*(Ctrace*(2*I)+2*Ckin*‖Q‖)*(Cρ^2+1)*
        weightedInverseSourceSobolevNorm src 0 := by
  intro P₀ Csound Ctrace Ckin
  let τ := timeMeasure T
  let r := ∫ t, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space) ∂τ
  let ell := Real.pi/T*Real.exp (-r/2)
  have hr : 0 ≤ r := integral_nonneg fun _ => lpNorm_nonneg
  obtain ⟨U,Ξ,V,hU,hΞ,hV,hBound⟩ := exists_weightedCoupledBaseTrace_bound (r := r)
    hT ha hA hM hK hα hr hκ D D' hD' L hL Q J Y hTotal hρ hRange hVol mγ hγ hRate hDisp
  let Iclosed := Icc (0:ℝ) T
  let Ksound (t : Iclosed) (x : Space) :=
    ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^(2:ℝ)-1) • P₀
  have hSmooth (t : Iclosed) : ContDiff ℝ ∞ (Ksound t) := by
    let M := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀
    have hPow : ContDiff ℝ ∞ (fun x => c (t,x)^2-1) := ((hc t).pow 2).sub contDiff_const
    have hEq : Ksound t = fun x => ContinuousLinearMap.id ℝ AcousticFibre+M (c (t,x)^2-1) := by
      funext x
      simp only [Ksound,Real.rpow_two,M,smulRight_apply,id_apply]
    rw [hEq]
    exact contDiff_const.add (M.contDiff.comp hPow)
  have hCoeffs := soundSquareMultiplier_finite_spatial_coefficients_of_background 0 hMin
    (Or.inl rfl : (2:ℝ) = 2 ∨ (2:ℝ) = -2) c v hc hv (fun t x => (hSound t x).1)
    Bg hBg hBg₀ (ContinuousLinearMap.id ℝ AcousticFibre) P₀
  obtain ⟨W,hW,hWRep⟩ :=
    exists_trace_spatialJets_of_finiteMultiplier Ksound hSmooth hCoeffs (fun _ => Y.energyTrace)
      (fun _ l _ h => (Nat.not_lt_zero l.length h).elim)
  have hne (t : Iclosed) (x : Space) : c (t,x) ≠ 0 := (hMin.trans_le (hSound t x).1).ne'
  have hRep (t : Iclosed) : (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd) := by
    filter_upwards [hWRep t] with x hx
    rw [hx]
    have hnz : (c (t,x))^2 ≠ 0 := pow_ne_zero _ (hne t x)
    let y : AcousticFibre := Y.energyTrace t x
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change y.fst = _
      simp only [Ksound,Real.rpow_two,add_apply,id_apply,smul_apply]
      change y.fst = (c (t,x)^2)⁻¹*(y.fst+(c (t,x)^2-1)*y.fst)
      rw [show y.fst+(c (t,x)^2-1)*y.fst = c (t,x)^2*y.fst by ring,
        ← mul_assoc,inv_mul_cancel₀ hnz,one_mul]
    · change y.snd = _
      simp only [Ksound,Real.rpow_two,add_apply,id_apply,smul_apply]
      change y.snd = y.snd+(c (t,x)^2-1) • (0:Space)
      rw [smul_zero,add_zero]
  have hSoundBound : ‖W []‖ ≤ Csound*‖Y.energyTrace‖ :=
    Y.norm_symmetricTrace_le_of_soundRange (W []) hne hRep hMax (fun t x => (hSound t x).2)
  let rate : List Space → spaceFirstL2 T := fun _ => slabSpatialSlices T V
  let disp : List Space → spaceFirstL2 T := fun _ => slabSpatialSlices T Ξ
  let top : PhysicalInverseSpatialReadout J Y 0 := {
    velocity := fun _ => U
    acoustic := W
    rate := rate
    displacement := disp
    velocity_spatial := fun _ l _ h => (Nat.not_lt_zero l.length h).elim
    acoustic_spatial := hW
    rate_spatial := fun l _ h => (Nat.not_lt_zero l.length h).elim
    displacement_spatial := fun l _ h => (Nat.not_lt_zero l.length h).elim
    velocity_ae := by
      filter_upwards [traceToLp_ae hT.le U,hU] with t ht hUt
      rw [ht]
      exact hUt
    acoustic_rep := hRep
    kinematics_ae := by
      have hVr : (slabSpatialSlices T).symm (rate []) = V := (slabSpatialSlices T).symm_apply_apply V
      have hDr : (slabSpatialSlices T).symm (disp []) = Ξ := (slabSpatialSlices T).symm_apply_apply Ξ
      rw [hVr,hDr]
      filter_upwards [hV,hΞ] with t ht hxt
      exact ht.and hxt
  }
  have hSound₁ : 1 ≤ Csound := by
    dsimp only [Csound]
    exact le_add_of_nonneg_right (by positivity)
  have hSound₀ : 0 ≤ Csound := zero_le_one.trans hSound₁
  have hEll : 0 ≤ ell := mul_nonneg (div_nonneg Real.pi_pos.le hT.le) (Real.exp_nonneg _)
  have hDriveBound := norm_originalDensityDrive_le_weightedSourceSobolevNorm hcMeas hρCap D src hDrive hSrc 0
  have hI : 0 ≤ 2*I := (norm_nonneg L).trans hL
  have hCtrace : 0 ≤ Ctrace := by dsimp only [Ctrace]; positivity
  have hCkin : 0 ≤ Ckin := by dsimp only [Ckin]; positivity
  have hCost : 0 ≤ Csound*(Ctrace*(2*I)+2*Ckin*‖Q‖) :=
    mul_nonneg hSound₀ (add_nonneg (mul_nonneg hCtrace hI) (by positivity))
  refine ⟨top,?_⟩
  calc
    top.sobolevSize 0 ≤ ‖U‖+‖W []‖+‖V‖+ell*‖Ξ‖ := by
      have h := weightedInversePhysicalSobolevNorm_zero_le hT.le
        (fun _ => U) W rate disp (r := r)
      change weightedInversePhysicalSobolevNorm 0 r (fun _ => U) W rate disp ≤ _
      simpa only [rate,disp,ell,(slabSpatialSlices T).norm_map] using h
    _ ≤ ‖U‖+Csound*‖Y.energyTrace‖+‖V‖+ell*‖Ξ‖ :=
      add_le_add (add_le_add (add_le_add le_rfl hSoundBound) le_rfl) le_rfl
    _ ≤ Csound*(‖U‖+‖Y.energyTrace‖+‖V‖+ell*‖Ξ‖) := by
      rw [mul_add,mul_add,mul_add]
      exact add_le_add (add_le_add (add_le_add
        (le_mul_of_one_le_left (norm_nonneg _) hSound₁) le_rfl)
        (le_mul_of_one_le_left (norm_nonneg _) hSound₁))
        (le_mul_of_one_le_left (mul_nonneg hEll (norm_nonneg _)) hSound₁)
    _ ≤ Csound*((Ctrace*(2*I)+2*Ckin*‖Q‖)*‖D‖) := mul_le_mul_of_nonneg_left hBound hSound₀
    _ = (Csound*(Ctrace*(2*I)+2*Ckin*‖Q‖))*‖D‖ := (mul_assoc _ _ _).symm
    _ ≤ (Csound*(Ctrace*(2*I)+2*Ckin*‖Q‖))*((Cρ^2+1)*weightedInverseSourceSobolevNorm src 0) :=
      mul_le_mul_of_nonneg_left hDriveBound hCost
    _ = _ := (mul_assoc _ _ _).symm

end ChaplyginBlowup.Acoustic
