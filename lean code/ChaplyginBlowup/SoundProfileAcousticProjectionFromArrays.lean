import ChaplyginBlowup.SoundProfileProjectedAcousticBudget
import ChaplyginBlowup.SoundProfileAcousticSubwordReadout

/-! Close the actual projected source estimate starting from the finite
physical arrays of the three-term input. -/

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 9500000 in
theorem acousticRemainder_projected_coordinateWord_bounds_of_arrays
    {T a R A r s M δ amp H₂ H₀ : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hamp : 0 < amp) (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀)
    {K : Set Space} (hK : IsClosed K) (Y b : SpaceTime → Space) (F R' : SoundProfile)
    (t : Icc (0:ℝ) T) (m k j : ℕ) (l : Fin m → Fin 3) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let C := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
    let Cnorm := 3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*M*M
    let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*Cnorm
    let r' := (1+3*δ⁻¹*Q)*r
    let D := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*M
    let cost := 3*(1+3*D*M)*C
    ContinuousOn Y S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Periodic (fun θ => F (z,θ)) (2*Real.pi)) →
    (∀ z ∈ S, Y z ∈ K → δ ≤ ‖b z‖^2) →
    (∀ z ∈ Ω, Y z.1 ∉ K → F z = 0) →
    EqOn R' (fun z => profileAcousticPhaseProjection (b z.1) (F z)) Ω →
    (∀ x, Y (t,x) ∈ K → ∀ v : List SpaceTime, v.Sublist dirs →
      ‖orderedDerivativeWithin S v b (t,x)‖ ≤ M*weight v.length A r) →
    (∀ k' ≤ k, ∀ m' ≤ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis amp⁻¹ (profileSoundFibre F) k' t (m'+j)
      MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ H₂*weight (m'+k'+j) A s ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight (m'+k'+j) A s) →
    ∀ v : List SpaceTime, v.Sublist dirs → let out := closedProfileAngleWord t v j R'
    (∀ y, ‖out y‖ ≤ amp*((cost*H₀)*weight (v.length+j) A (max r' s))) ∧
    eLpNorm (fun y : Space × ℝ => conjugatingWeight a R y.1 • out y) 2 ν ≤
      ENNReal.ofReal (amp*((cost*H₂)*weight (v.length+j) A (max r' s))) := by
  intro S Ω dirs ν C Cnorm Q r' D cost hY hb hF hp hSize hOff hEq hNormal hArrays v hv out
  have hC : 0 ≤ C := norm_nonneg _
  have hInput := closedProfileAcoustic_subword_bounds_of_arrays hT hamp F t m k j l hF hp hArrays
  have h := acousticRemainder_projected_closedWord_bounds hT hA hr hs hM hδ hamp.le
    (mul_nonneg hC h₂) (mul_nonneg hC h₀) hK Y b F R' t v j (conjugatingWeight a R)
    (conjugatingWeight_contDiff a R).continuous ν hY hb hF hSize hOff hEq
    (fun x hx u hu => hNormal x hx u (hu.trans hv)) (fun u hu => hInput u (hu.trans hv))
  simpa only [out,cost,D,r',Q,Cnorm,mul_assoc] using h

end ChaplyginBlowup.Acoustic
