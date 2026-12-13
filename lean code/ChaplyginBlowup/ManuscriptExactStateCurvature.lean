import ChaplyginBlowup.ExactClosedBackgroundInverseResiduals
import ChaplyginBlowup.ExactClosedBackgroundMeanRadius

/-! Reuse the strict coercivity on the same exact corrected state. Its
off-shell residuals vanish, so the curvature is the actual enthalpy Hessian. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic

/-- Continuous differentiability on the closed slab passes from the solved
pair to each of its physical representatives, including the sound speed. -/
theorem closedSoundState_contDiffOn_of_physicalPair {T : ℝ} (hT : 0 < T)
    (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (hU : ContDiffOn ℝ ∞ (fun w : SpaceTime => u (projIcc 0 T hT.le w.1) w.2)
      (Icc 0 T ×ˢ (univ : Set Space)))
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hField : ∀ (t : Icc (0:ℝ) T) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) :
    ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)) := by
  have hc := ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hU).add
    (contDiffOn_const (c := (1:ℝ)))
  have hv := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hU
  refine ⟨hc.congr ?_,hv.congr ?_⟩
  · rintro ⟨t,x⟩ ht
    change c (t,x) = (u (projIcc 0 T hT.le t) x).fst+1
    rw [projIcc_of_mem hT.le ht.1]
    exact (hField ⟨t,ht.1⟩ x).1
  · rintro ⟨t,x⟩ ht
    change v (t,x) = (u (projIcc 0 T hT.le t) x).snd
    rw [projIcc_of_mem hT.le ht.1]
    exact (hField ⟨t,ht.1⟩ x).2

/-- Read the sound equations from the same Euler solution on the window.
Only values on the window are used in the one-sided time derivatives. -/
theorem soundEquations_of_exactClosedState {T : ℝ} {u : Flow}
    (hu : SolvesOn u T) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hField : ∀ (t : Icc (0:ℝ) T) x, c (t,x) = (u.ρ t x)⁻¹ ∧ v (t,x) = u.v t x) :
    SoundEquations (fun t x => v (t,x)) (fun t x => c (t,x)) T := by
  have hE := (solves_iff_sound_equations hu.positiveTime hu.smoothV hu.smoothRho hu.positiveRho).mp hu
  intro t ht x
  have htc : t ∈ Icc (0:ℝ) T := Ico_subset_Icc_self ht
  have hC : (fun y => c (t,y)) = (fun y => (u.ρ t y)⁻¹) := funext fun y => (hField ⟨t,htc⟩ y).1
  have hV : (fun y => v (t,y)) = u.v t := funext fun y => (hField ⟨t,htc⟩ y).2
  have hbefore : Iio T ∈ 𝓝 t := isOpen_Iio.mem_nhds ht.2
  have htimeC : (fun s => c (s,x)) =ᶠ[𝓝[Ici (0:ℝ)] t] (fun s => (u.ρ s x)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hbefore] with s h₀ h₁
    exact (hField ⟨s,⟨h₀,h₁.le⟩⟩ x).1
  have htimeV : (fun s => v (s,x)) =ᶠ[𝓝[Ici (0:ℝ)] t] (fun s => u.v s x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hbefore] with s h₀ h₁
    exact (hField ⟨s,⟨h₀,h₁.le⟩⟩ x).2
  obtain ⟨hm,hp⟩ := hE t ht x
  constructor
  · change derivWithin (fun s => c (s,x)) (Ici 0) t +
        fderiv ℝ (fun y => c (t,y)) x (v (t,x)) = c (t,x) * divergence (fun y => v (t,y)) x
    simp only [htimeC.derivWithin_eq_of_mem ht.1,hC,hV,(hField ⟨t,htc⟩ x).1,(hField ⟨t,htc⟩ x).2]
    exact hm
  · change derivWithin (fun s => v (s,x)) (Ici 0) t +
        fderiv ℝ (fun y => v (t,y)) x (v (t,x)) = c (t,x) • gradient (fun y => c (t,y)) x
    simp only [htimeV.derivWithin_eq_of_mem ht.1,hC,hV,(hField ⟨t,htc⟩ x).1,(hField ⟨t,htc⟩ x).2]
    exact hp

/-- Identify the exact-state curvature using the actual sound speed and
velocity of the trial record, and retain its prescribed lower margin. -/
theorem ManuscriptNewtonTrialLowGeometry.exactState_curvature_and_margin
    {T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R : ℝ} {bLin : ℕ}
    {u : Flow} (hu : SolvesOn u T) (hd : 0 < d)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {Bg : List Space → TimeSobolev.Trace T EnergySpace}
    (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (hField : ∀ (t : Icc (0:ℝ) T) x, c (t,x) = (u.ρ t x)⁻¹ ∧ v (t,x) = u.v t x) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let ρ (w : SpaceTime) := (c w)⁻¹
    let H := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ))
    EqOn ρ (Function.uncurry u.ρ) S ∧ SoundEquations (fun t x => v (t,x)) (fun t x => c (t,x)) T ∧
    EqOn (relativeMassResidual ρ v) 0 S ∧ EqOn (momentumResidual ρ v) 0 S ∧
    EqOn (velocityJacobian (momentumResidual ρ v)) 0 S ∧
    EqOn (jacobiCurvature ρ v) H S ∧ EqOn (effectiveJacobiCurvature ρ v) H S ∧
    (∀ᵐ w ∂slabVolume T, ‖H w‖ ≤ g.curvature_norm) ∧
    (∀ᵐ w ∂slabVolume T, ∀ x : Space, ⟪H w x,x⟫ ≤ g.curvature_upper*‖x‖^2) ∧
    ManuscriptNewtonTrialLowGeometry.massIntegral T c v = 0 ∧
    κ₀ ≤ g.coercivity ∧ g.coercivity ≤ 1-(g.curvature_upper*T^2/Real.pi^2) := by
  intro S ρ H
  have hDensity : EqOn ρ (Function.uncurry u.ρ) S := by
    rintro ⟨t,x⟩ ht
    change (c (t,x))⁻¹ = u.ρ t x
    rw [(hField ⟨t,ht.1⟩ x).1,inv_inv]
  have hExact := soundEquations_of_exactClosedState hu hField
  have hPos : ∀ w ∈ S, 0 < c w := fun w hw => hd.trans_le (g.sound_range w.1 hw.1 w.2).1
  obtain ⟨hMass,hMom,hDmom,_,_,_,_⟩ := exactClosedBackground_inverse_residuals hu.positiveTime
    (U := univ) isOpen_univ hc.contDiffOn hv.contDiffOn (subset_univ S) hPos hExact
  obtain ⟨_,hIntegral⟩ := exactClosedBackground_massCaps_zero hu.positiveTime.le hMass
  have hRaw : EqOn (jacobiCurvature ρ v) H S := by
    intro w hw
    have hm : relativeMassResidual ρ v w = 0 := hMass hw
    have hdm : velocityJacobian (momentumResidual ρ v) w = 0 := hDmom hw
    ext x
    simp [jacobiCurvature,hm,hdm,H]
  have hCurv : EqOn (effectiveJacobiCurvature ρ v) H S := by
    intro w hw
    have hm : relativeMassResidual ρ v w = 0 := hMass hw
    have hdm : velocityJacobian (momentumResidual ρ v) w = 0 := hDmom hw
    ext x
    simp [effectiveJacobiCurvature,hm,hdm,H]
  have hSlab : ∀ᵐ w ∂slabVolume T, w ∈ S :=
    ae_slab_of_forall_interior fun w hw => ⟨Ioo_subset_Icc_self hw.1,hw.2⟩
  have hNorm : ∀ᵐ w ∂slabVolume T, ‖H w‖ ≤ g.curvature_norm := by
    filter_upwards [g.curvature_norm_bound,hSlab] with w hw hIn
    rwa [← hRaw hIn]
  have hSign : ∀ᵐ w ∂slabVolume T, ∀ x : Space, ⟪H w x,x⟫ ≤ g.curvature_upper*‖x‖^2 := by
    filter_upwards [g.curvature_upper_bound,hSlab] with w hw hIn
    rwa [← hCurv hIn]
  have hCoercive := g.effective_margin
  rw [hIntegral,Real.exp_zero,mul_one] at hCoercive
  exact ⟨hDensity,hExact,hMass,hMom,hDmom,hRaw,hCurv,hNorm,hSign,hIntegral,g.coercivity_lower,hCoercive⟩

end ChaplyginBlowup.Acoustic
