import ChaplyginBlowup.ScaledSoundTrialPhysicalDerivativeBounds
import ChaplyginBlowup.WeightedSoundVelocityJacobianDerivative

/-! The low graph norm bounds the mixed and second spatial derivatives
needed for the material derivative of the actual trial Jacobian. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 17000000 in
theorem exists_scaledSoundTrial_velocityJacobianDerivativeBound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T freq a R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → ∀ {b : ℕ}, 6 ≤ b →
      let p := zero_lt_one.trans_le hf
      let E := ScaledSoundCorrectionSpace hT.le p b
      let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (base w : E),
      (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) u = w) →
      ∀ (uExact uBase : Icc (0:ℝ) T → Space → AcousticFibre) (v : SpaceTime → Space),
      (∀ t, ContDiff ℝ ∞ (uExact t)) → (∀ t, ContDiff ℝ ∞ (uBase t)) → ContDiff ℝ 2 v →
      (∀ (t : Icc (0:ℝ) T) x, (uExact t x-uBase t x).snd = v (t,x)) →
      (∀ t, (Z (base+w) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • uExact t x) →
      (∀ t, (Z base t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • uBase t x) →
      ∀ (t : Icc (0:ℝ) T) x, conjugatingWeight a R x*
        ‖fderiv ℝ (velocityJacobian v) (t,x)‖ ≤ C*(freq^6*‖w‖) := by
  let data := exists_scaledSoundTrial_weightedDerivativeBounds 2
  let K := data.choose
  obtain ⟨hK,hData⟩ := data.choose_spec
  refine ⟨12*K,mul_pos (by norm_num) hK,?_⟩
  intro T freq a R hT hf ha hUpper hR b hb p E Z base w hLifts uExact uBase v hExact hBase hv
    hVel hExRep hBaseRep
  obtain ⟨U,hU,hTime,hEq,hPoint⟩ :=
    @hData T freq a R hT hf ha hUpper hR b hb base w hLifts uExact uBase
      (fun t => (hExact t).continuous) (fun t => (hBase t).continuous) hExRep hBaseRep
  let F (z : SpaceTime) := U 0 z.1 z.2
  let W (z : SpaceTime) := (F z).snd
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let M := K*(freq^6*‖w‖)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hF : ContDiff ℝ 2 F := hU
  have hW : ContDiff ℝ 2 W := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp hF
  have hSame (t : I) : (fun y => W (t,y)) = fun y => v (t,y) :=
    funext fun y => (congrArg (fun z : AcousticFibre => z.snd) (hEq t y)).trans (hVel t y)
  have hJ : EqOn (velocityJacobian W) (velocityJacobian v) S := by
    intro z hz
    change fderiv ℝ (fun y => W (z.1,y)) z.2 = fderiv ℝ (fun y => v (z.1,y)) z.2
    exact congrArg (fun f : Space → Space => fderiv ℝ f z.2) (hSame ⟨z.1,hz.1⟩)
  have hTrep (t : I) : (fun y => directional (1,0) F (t,y)) = U 1 t := by
    funext y
    have hDer := hasDerivAt_timeSlice (z := ((t:ℝ),y)) (hF.differentiable (by norm_num) _)
    exact hDer.unique (hTime 0 t y)
  have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  intro t x
  have hC : ContDiff ℝ ∞ (fun y => F (t,y)) := by
    have hh : (fun y => F (t,y)) = uExact t-uBase t := funext (hEq t)
    rw [hh]
    exact (hExact t).sub (hBase t)
  have hX : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ x⟩
  have hWJ : DifferentiableAt ℝ (velocityJacobian W) (t,x) :=
    ((velocityJacobian_contDiffOn_one_of_two isOpen_univ hW.contDiffOn).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
  have hvJ : DifferentiableAt ℝ (velocityJacobian v) (t,x) :=
    ((velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
  have hD : fderiv ℝ (velocityJacobian W) (t,x) = fderiv ℝ (velocityJacobian v) (t,x) := by
    rw [← hWJ.fderivWithin (hUnique _ hX),← hvJ.fderivWithin (hUnique _ hX)]
    exact fderivWithin_congr' hJ hX
  have h₀ : conjugatingWeight a R x*‖directional (1,0) F (t,x)‖ ≤ M := by
    rw [show directional (1,0) F (t,x) = U 1 t x from congrFun (hTrep t) x]
    exact hPoint 1 [] (by simp) t x
  have h₁ (i : Fin 3) : conjugatingWeight a R x*
      ‖directional (axis i) (fun y => directional (1,0) F (t,y)) x‖ ≤ M := by
    rw [hTrep t]
    exact hPoint 1 [i] (by simp) t x
  have h₂ (m : Fin 2 → Fin 3) : conjugatingWeight a R x*
      ‖orderedDerivative ((List.ofFn m).map axis) (fun y => F (t,y)) x‖ ≤ M :=
    hPoint 0 (List.ofFn m) (by simp) t x
  have h := @weightedSoundVelocity_fderiv_jacobian_le F hF (t:ℝ) x a R M hM hC h₀ h₁ h₂
  change conjugatingWeight a R x*‖fderiv ℝ (velocityJacobian W) (t,x)‖ ≤ 12*M at h
  rw [hD] at h
  exact h.trans_eq (by dsimp only [M]; ring)

end ChaplyginBlowup.Acoustic
