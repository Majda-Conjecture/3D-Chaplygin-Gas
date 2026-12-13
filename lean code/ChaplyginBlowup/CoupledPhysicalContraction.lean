import ChaplyginBlowup.CoupledPhysicalEnergy
import ChaplyginBlowup.CoupledRadialContraction
import ChaplyginBlowup.AcousticForceMassNorm

/-! Radial feedback controls the norm of the actual coupled operator.
This uses the large-gradient background through its radial envelope. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic TimeSobolev

set_option maxHeartbeats 6100000 in
theorem AcousticDriveSolution.feedback_norm_of_jointTrace {T b : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (Z : AcousticDriveSolution T hT c v f J)
    (hUpper : ∀ᵐ z ∂slabVolume T, ρ z ≤ b)
    {Ω : SpaceTime → Space →L[ℝ] Space} (hΩ : MemLp Ω ⊤ ((timeMeasure T).prod volume))
    {β : ℝ → ℝ} (hβ : ∀ r ∈ Ioi 0, 0 ≤ β r) (hMono : AntitoneOn β (Ioi 0))
    (hSkew : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), 0 < ‖z.2‖ → ‖Ω z‖ ≤ β ‖z.2‖)
    (P : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
    (hP : ∀ Y : SlabEnergy T, (P Y : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ]
      fun z => -Ω z ((Y z).snd)) :
    ‖P (jointEnergyTrace hT.le Z.energyTrace)‖ₑ ≤
      (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)*
        eLpNorm β 2 (volume.restrict (Ioi 0))*localEnergy (timeMeasure T) Z.state.size := by
  let μ := slabMassMeasure T ρ
  let σ := (timeMeasure T).prod (volume : Measure Space)
  let Y := jointEnergyTrace hT.le Z.energyTrace
  have hσ : slabVolume T = σ := slabVolume_eq_prod T
  have hAc : μ ≪ σ := by
    rw [← hσ]
    exact withDensity_absolutelyContinuous _ _
  have hPY : (P Y : SpaceTime → Space) =ᵐ[μ] fun z => -Ω z (Z.state.q z) := by
    filter_upwards [hP Y,hAc.ae_le Z.state_eq_jointEnergyTrace] with z hz hw
    have hState : (Y z).snd = Z.state.q z :=
      (congrArg (fun w : AcousticFibre => w.snd) hw).symm
    exact hz.trans (congrArg (fun w : Space => -Ω z w) hState)
  obtain ⟨W,hW,hNorm⟩ := exists_massAcousticFeedback hUpper Z.state Z.state_l2 hΩ hβ hMono hSkew
  have hEq : W = P Y := Lp.ext (hW.trans hPY.symm)
  simpa only [hEq] using hNorm

set_option maxHeartbeats 13000000 in
theorem coupledPhysicalFeedback_norm_le_half {T a b C κ ell : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hEll : 0 ≤ ell) (hEllT : ell ≤ C*T)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ} (hc : Measurable c)
    {A : SpaceTime → Space →L[ℝ] Space} {β : ℝ → ℝ}
    (hβ : ∀ r ∈ Ioi 0, 0 ≤ β r) (hMono : AntitoneOn β (Ioi 0))
    (hβm : AEStronglyMeasurable β (volume.restrict (Ioi 0))) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let μ := slabMassMeasure T ρ
    let F := SlabEnergy T
    let V := MassSlabL2 T ρ
    let Ω := velocitySkew v
    (∀ᵐ z ∂slabVolume T, a ≤ ρ z ∧ ρ z ≤ b) →
    AEStronglyMeasurable A (slabVolume T) →
    AEStronglyMeasurable (velocityJacobian v) (slabVolume T) →
    MemLp A ⊤ σ → MemLp Ω ⊤ σ →
    (∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖A z‖ ≤ β ‖z.2‖ ∧ ‖velocityJacobian v z‖ ≤ β ‖z.2‖) →
    (∀ᵐ z ∂σ, 0 < ‖z.2‖ → ‖Ω z‖ ≤ β ‖z.2‖) →
    ∀ (U : V →L[ℝ] V) (D : V →L[ℝ] F) (P : F →L[ℝ] V) (S : F →L[ℝ] Trace T EnergySpace),
    (∀ g : V, ∃ ξ dξ : TimeL2 T SpatialL2,
      Nonempty (PhysicalJacobiKinematics X v ρ ξ dξ (U g)) ∧ ‖dξ‖ ≤ (ell/κ)*‖g‖ ∧ ‖ξ‖ ≤ ell*‖dξ‖) →
    (∀ u : V, (D u : SpaceTime → AcousticFibre) =ᵐ[σ] fun z => energyPairMap (0,-A z (u z))) →
    (∀ Y : F, (P Y : SpaceTime → Space) =ᵐ[μ] fun z => -Ω z ((Y z).snd)) →
    (∀ g : F, ∃ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd),
      Z.energyTrace = S g) →
    ∀ Csound : ℝ≥0∞,
    (∀ g : SpaceTime → Space, MemLp g 2 σ → ∀ Z : AcousticDriveSolution T hT c v 0 g,
      localEnergy τ Z.state.size ≤ Csound*sourceNorm τ g) →
    let r := volume.restrict (Ioi (0:ℝ))
    let n := eLpNorm β 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm β 4 r
    let M := (ENNReal.ofReal b)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹)
    let C₁ := Csound*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹))
    let K := M*C₁*ENNReal.ofReal (C/κ)*(1+ENNReal.ofReal C)
    n ≤ 1 → K*n^2 ≤ (2:ℝ≥0∞)⁻¹ →
    ‖(P.comp (jointEnergyTrace hT.le)).comp (S.comp (D.comp U))‖ ≤ 1/2 := by
  intro ρ τ σ μ F V Ω hρ hAm hVm hAv hΩ hEnv hSkew U D P S hKine hDrive hP hS
    Csound hSound r n M C₁ K hn hSmall
  apply opNorm_le_bound _ (by norm_num)
  intro g
  let u := U g
  let q := D u
  let J (z : SpaceTime) := -A z (u z)
  have hσ : slabVolume T = σ := slabVolume_eq_prod T
  have hU : MemLp (u : SpaceTime → Space) 2 σ := by
    rw [← hσ]
    exact ((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).mono_measure
      (slabVolume_le_massMeasure ha (hρ.mono fun _ hz => hz.1))
  have hJ : MemLp J 2 σ := (momentum_clm_memLp hAv hU).neg
  obtain ⟨Y,hY⟩ := hS q
  have hScalar : (fun z => c z^2*(q z).fst) =ᵐ[σ] (0 : SpaceTime → ℝ) := by
    filter_upwards [hDrive u] with z h
    rw [h]
    change c z^2*0 = 0
    exact mul_zero _
  have hVector : (fun z => (q z).snd) =ᵐ[σ] J := by
    filter_upwards [hDrive u] with z h
    rw [h]
    rfl
  let Z := Y.congr_rhs hScalar hVector
  have hTrace : Z.energyTrace = S q := hY
  let W := P (jointEnergyTrace hT.le (S q))
  obtain ⟨ξ,dξ,⟨Q⟩,hd,hξ⟩ := hKine g
  have hCoeff₁ := hEnv.mono (fun z hz hz₀ => (hz hz₀).1)
  have hCoeff₂ := hEnv.mono (fun z hz hz₀ => (hz hz₀).2)
  have hCost := Q.radial_force_bound ha hc.inv.aemeasurable (hρ.mono fun _ hz => hz.1)
    hβ hMono hAm.neg hVm
    (A := -A) (hCoeff₁.mono fun z hz hz₀ => by simpa only [Pi.neg_apply,norm_neg] using hz hz₀) hCoeff₂
  have hSoundCost : localEnergy τ Z.state.size ≤
      C₁*(eLpNorm β 2 r*‖dξ‖ₑ+eLpNorm (fun t => β t^2) 2 r*‖ξ‖ₑ) :=
    ((hSound J hJ Z).trans (mul_le_mul' le_rfl hCost)).trans_eq (by
      simp only [C₁,r,mul_assoc])
  have hNorm := Z.feedback_norm_of_jointTrace (hρ.mono fun _ hz => hz.2)
    hΩ hβ hMono hSkew P hP
  rw [hTrace] at hNorm
  have hBound : ‖W-(0:V)‖ₑ ≤ K*n^2*‖g-(0:V)‖ₑ := by
    apply coupled_radial_contraction hT hC hκ hEll hEllT hβm g 0 W 0 dξ ξ
      (by simpa only [sub_zero] using hd) hξ (A := C₁) (M := M)
      (X := localEnergy τ Z.state.size) hn hSoundCost
    simpa only [sub_zero] using hNorm
  have h := coupled_to_norm_contraction hSmall (0:V) g 0 W 0 hBound
  change ‖W‖ ≤ (1/2:ℝ)*‖g‖
  simpa only [zero_add,sub_zero] using h

end ChaplyginBlowup.Acoustic
