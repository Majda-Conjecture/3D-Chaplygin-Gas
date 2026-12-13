import ChaplyginBlowup.PhaseGraphClosedTimeProperties
import ChaplyginBlowup.PhaseTimeJetExpansion

/-! The spatial multiplier commutes with the normalized profile time
operator. Thus the product is differentiated on the cylinder. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 8500000 in
theorem phaseScaledTimeOperatorWithin_smul_spatial {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    (r : ℝ) (φ : SpaceTime → ℝ) {spatialWeight : Space → ℝ} (hspatialWeight : Differentiable ℝ spatialWeight)
    {F : SpaceTime × ℝ → E} (hF : DifferentiableOn ℝ F (S ×ˢ (univ : Set ℝ))) :
    EqOn (phaseScaledTimeOperatorWithin S r φ (fun w => spatialWeight w.1.2 • F w))
      (fun w => spatialWeight w.1.2 • phaseScaledTimeOperatorWithin S r φ F w) (S ×ˢ (univ : Set ℝ)) := by
  let Ω := S ×ˢ (univ : Set ℝ)
  let J : SpaceTime × ℝ →L[ℝ] Space := (snd ℝ ℝ Space).comp (fst ℝ SpaceTime ℝ)
  intro w hw
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  let A := (fderiv ℝ spatialWeight (J w)).comp J
  have hA : HasFDerivWithinAt (fun z => spatialWeight z.1.2) A Ω w :=
    ((hspatialWeight (J w)).hasFDerivAt.comp w J.hasFDerivAt).hasFDerivWithinAt
  have hD := (hA.smul ((hF w hw).hasFDerivWithinAt)).fderivWithin (hΩ w hw)
  have hd (d : SpaceTime × ℝ) (hd : d.1.2 = 0) :
      fderivWithin ℝ (fun z => spatialWeight z.1.2 • F z) Ω w d = spatialWeight w.1.2 • fderivWithin ℝ F Ω w d := by
    have hAd : A d = 0 := by
      change fderiv ℝ spatialWeight (J w) d.1.2 = 0
      rw [hd,map_zero]
    change (fderivWithin ℝ ((fun z : SpaceTime × ℝ => spatialWeight z.1.2) • F) Ω w) d = _
    rw [hD]
    simp only [Ω,add_apply,smul_apply,smulRight_apply,hAd,zero_smul,add_zero]
  change r • fderivWithin ℝ (fun z => spatialWeight z.1.2 • F z) Ω w ((1,0),0) +
      fderivWithin ℝ φ S w.1 (1,0) • fderivWithin ℝ (fun z => spatialWeight z.1.2 • F z) Ω w (0,1) =
    spatialWeight w.1.2 • (r • fderivWithin ℝ F Ω w ((1,0),0)+
      fderivWithin ℝ φ S w.1 (1,0) • fderivWithin ℝ F Ω w (0,1))
  rw [hd _ rfl,hd _ rfl,smul_add,smul_comm r (spatialWeight w.1.2),
    smul_comm (fderivWithin ℝ φ S w.1 (1,0)) (spatialWeight w.1.2)]

set_option maxHeartbeats 9500000 in
theorem phaseScaledTimeOperatorWithin_iterate_smul_spatial {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    (r : ℝ) {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ ∞ φ S)
    {spatialWeight : Space → ℝ} (hspatialWeight : ContDiff ℝ ∞ spatialWeight)
    {F : SpaceTime × ℝ → E} (hF : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) (q : ℕ) :
    EqOn (((phaseScaledTimeOperatorWithin S r φ)^[q]) (fun w => spatialWeight w.1.2 • F w))
      (fun w => spatialWeight w.1.2 • ((phaseScaledTimeOperatorWithin S r φ)^[q]) F w) (S ×ˢ (univ : Set ℝ)) := by
  let Ω := S ×ˢ (univ : Set ℝ)
  let op := phaseScaledTimeOperatorWithin (E := E) S r φ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have hs (n : ℕ) : ContDiffOn ℝ ∞ (op^[n] F) Ω := by
    induction n with
    | zero => exact hF
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact phaseScaledTimeOperatorWithin_smooth hS r hφ ih
  change EqOn (op^[q] (fun w => spatialWeight w.1.2 • F w)) (fun w => spatialWeight w.1.2 • op^[q] F w) Ω
  induction q with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro w hw
    simp only [Function.iterate_succ_apply']
    have hD := fderivWithin_congr' (𝕜 := ℝ) ih hw
    have he : op (op^[n] (fun z => spatialWeight z.1.2 • F z)) w =
        op (fun z => spatialWeight z.1.2 • op^[n] F z) w := by
      exact congrArg (fun L : (SpaceTime × ℝ) →L[ℝ] E =>
        r • L ((1,0),0) + fderivWithin ℝ φ S w.1 (1,0) • L (0,1)) hD
    exact he.trans (phaseScaledTimeOperatorWithin_smul_spatial hS r φ
      (hspatialWeight.differentiable (by simp)) ((hs n).differentiableOn (by simp)) hw)

theorem phaseScaledTimeOperatorWithin_iterate_eqOn_open {S O : Set SpaceTime}
    (hO : IsOpen O) (hOS : O ⊆ S) (r : ℝ) (φ : SpaceTime → ℝ)
    (F : SpaceTime × ℝ → E) (q : ℕ) :
    EqOn (((phaseScaledTimeOperatorWithin S r φ)^[q]) F)
      (((phaseScaledTimeOperator r φ)^[q]) F) (O ×ˢ (univ : Set ℝ)) := by
  let Ω := S ×ˢ (univ : Set ℝ)
  let U := O ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := hO.prod isOpen_univ
  have hUS : U ⊆ Ω := prod_mono hOS Subset.rfl
  induction q with
  | zero => exact fun _ _ => rfl
  | succ q ih =>
    intro w hw
    have hN := hU.mem_nhds hw
    have hΩ : Ω ∈ 𝓝 w := mem_of_superset hN hUS
    have hS : S ∈ 𝓝 w.1 := mem_of_superset (hO.mem_nhds hw.1) hOS
    have hEq := ih.eventuallyEq_of_mem hN
    simp only [Function.iterate_succ_apply',phaseScaledTimeOperatorWithin,phaseScaledTimeOperator,directional]
    rw [fderivWithin_of_mem_nhds hΩ,fderivWithin_of_mem_nhds hS,hEq.fderiv_eq]

end ChaplyginBlowup.Acoustic
