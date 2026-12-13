import ChaplyginBlowup.SoundProfileAcousticProjectionFromArrays
import ChaplyginBlowup.SoundProfileAcousticInputPeriodicity
import ChaplyginBlowup.SoundProfilePhaseNormalFromFlow

/-! Use the actual projected remainder of the closed mean and transverse
equations with the same particle flow and the same period cylinder. -/

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray Angle DerivativeWeight

set_option maxHeartbeats 10000000 in
theorem closedProfileAcousticRemainder_flow_coordinateWord_bounds
    {T a R A r s H C H₂ H₀ amp : ℝ} {n N : ℕ} (hT : 0 < T) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s) (hH : 0 ≤ H) (hC : 0 ≤ C) (hamp : 0 < amp)
    (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀) {K : Set Space} (hK : IsClosed K)
    {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hFlow : ClosedSlabFlowRegularity T X v) (J : ℕ → ℝ) (hJ : J 0 ≤ H)
    (hDX : ProfileTotalJetBound T (velocityJacobian X) N 0 A r J)
    (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space)
    (R' : SoundProfile) (t : Icc (0:ℝ) T) (m k j : ℕ) (l : Fin m → Fin 3) :
    let p := 2*Real.pi
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let F := closedProfileAcousticInput T p n Z b M U κ
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let G := closedProfileKnownForcing T n b (Function.update V n (U n))
    let read (w : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (U n) w +
      (G w-averageOf p (fun β => G (w.1,β)))
    let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 p))
    let δ := (‖m₀‖/(1+H))^2
    let Cnorm := 3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*C*C
    let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*Cnorm
    let r' := (1+3*δ⁻¹*Q)*r
    let D := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*C
    let cost := 3*(1+3*D*C)*‖soundFibreEquiv.symm.toContinuousLinearMap‖
    ContinuousOn Y S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S →
    ContDiffOn ℝ ∞ κ Ω → ContDiffOn ℝ ∞ F Ω →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ i ∈ Finset.Icc 1 n, ∀ z ∈ S, Periodic (fun θ => U i (z,θ)) p) →
    (∀ z ∈ S, Periodic (fun θ => κ (z,θ)) p) →
    (∀ i ∈ Finset.Icc 1 n, ∀ w ∈ Ω, Y w.1 ∉ K → U i w = 0) →
    (∀ w ∈ Ω, Y w.1 ∉ K → κ w = 0) → (∀ w ∈ Ω, Y w.1 ∉ K → R' w = 0) →
    (∀ t ∈ I, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      (R' (z,θ)).fst = phaseLongitudinal (b z) (read (z,θ)).fst +
        (2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (κ (z,θ))) ∧
      (R' (z,θ)).snd = (read (z,θ)).snd +
        (fderiv ℝ (fun x => c (t,x)) z.2 (κ (z,θ))-c z*spatialDivergence (fun x => κ (x,θ)) z)) →
    (∀ x, Y (t,x) ∈ K → ∀ w : List SpaceTime, w.Sublist dirs →
      ‖orderedDerivativeWithin S w b (t,x)‖ ≤ C*weight w.length A r) →
    (∀ k' ≤ k, ∀ m' ≤ m,
      let L := profileSlabTimeWordJet transverseLabelAngleAxis amp⁻¹ (profileSoundFibre F) k' t (m'+j)
      MemLp L 2 (profileCylinderMeasure a R) ∧ lpNorm L 2 (profileCylinderMeasure a R) ≤ H₂*weight (m'+k'+j) A s ∧
      MemLp L ∞ (profileCylinderMeasure 0 R) ∧ lpNorm L ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight (m'+k'+j) A s) →
    ContDiffOn ℝ ∞ R' Ω ∧ (∀ z ∈ S, Periodic (fun θ => R' (z,θ)) p) ∧
    ∀ w : List SpaceTime, w.Sublist dirs → let out := closedProfileAngleWord t w j R'
    (∀ y, ‖out y‖ ≤ amp*((cost*H₀)*weight (w.length+j) A (max r' s))) ∧
    eLpNorm (fun y : Space × ℝ => conjugatingWeight a R y.1 • out y) 2 ν ≤
      ENNReal.ofReal (amp*((cost*H₂)*weight (w.length+j) A (max r' s))) := by
  intro p I S Ω Z F V G read dirs ν δ Cnorm Q r' D cost hY hb hv hc hκ hF hPhase hInv
    hEarlier hpU hpκ hoU hoκ hoR hRead hNormal hArrays
  have hp : 0 < p := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨hδ,hSize⟩ := closedProfile_phaseNormal_sq_lower_of_flow hm₀ hH hFlow J hJ hDX hPhase hInv
  have hOff := closedProfileAcousticInput_off_labels hT hp hn hK Y b Z M U κ hY hb hEarlier hoU hoκ
  have hEq := closedProfileAcousticRemainder_eq_projection_of_input X Y v b c M U κ R'
    hv hc hκ hInv hOff hoR hRead
  change EqOn R' (fun z => profileAcousticPhaseProjection (b z.1) (F z)) Ω at hEq
  have hPer := closedProfileAcousticInput_periodic hn Z b M U κ hpU hpκ
  obtain ⟨L,hL,_,hAgree⟩ := exists_closedProfile_acousticProjection_on_labels hδ Y b F R' hb hSize hOff hEq
  have hLift : ContDiffOn ℝ ∞ (fun z : SpaceTime × ℝ => L z.1) Ω :=
    hL.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  refine ⟨(hLift.clm_apply hF).congr hAgree, ?_, ?_⟩
  · intro z hz θ
    change R' (z,θ+p) = R' (z,θ)
    rw [hEq (show (z,θ+p) ∈ Ω from ⟨hz,mem_univ _⟩), hEq (show (z,θ) ∈ Ω from ⟨hz,mem_univ _⟩)]
    exact congrArg (profileAcousticPhaseProjection (b z)) (hPer z hz θ)
  · exact acousticRemainder_projected_coordinateWord_bounds_of_arrays hT hA hr hs hC hδ hamp h₂ h₀
      hK Y b F R' t m k j l hY hb hF hPer hSize hOff hEq hNormal hArrays

end ChaplyginBlowup.Acoustic
