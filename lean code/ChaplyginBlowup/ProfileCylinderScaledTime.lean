import ChaplyginBlowup.PhaseGraphClosedTimeJets
import ChaplyginBlowup.ProfileMixedWordBilinearWeight
import ChaplyginBlowup.TransverseLabelAngleDerivativeNorm

/-! Read the scaled phase time operator on the actual physical cylinder.
Both the slow time derivative and the angular term use the closed slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray

/-- Reassociate the physical profile so that the time slice has domain
`Space × ℝ`. -/
def cylinderProfile {E : Type*} (F : SpaceTime × ℝ → E) (z : ℝ × (Space × ℝ)) : E :=
  F ((z.1,z.2.1),z.2.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cylinderProfile_contDiffOn {T : ℝ} {F : SpaceTime × ℝ → E}
    (hF : ContDiffOn ℝ ∞ F ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (cylinderProfile F) (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × (Space × ℝ) => ((z.1,z.2.1),z.2.2)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  exact hF.comp h.contDiffOn (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)

theorem profileSlabTimeSlice_timeDerivative {T : ℝ} {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] (hT : 0 < T) {u : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (k : ℕ) (t : Icc (0:ℝ) T) :
    let dt (z : ℝ × D) := derivWithin (fun s => u (s,z.2)) (Icc 0 T) z.1
    ContDiffOn ℝ ∞ dt (Icc (0:ℝ) T ×ˢ (univ : Set D)) ∧
      profileSlabTimeSlice T dt k t = profileSlabTimeSlice T u (k+1) t := by
  intro dt
  refine ⟨?_,?_⟩
  · simpa only [dt,iteratedDerivWithin_succ',iteratedDerivWithin_zero] using
      profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hu 1
  · funext x
    exact congrFun (iteratedDerivWithin_succ' (n := k) (f := fun s => u (s,x))
      (s := Icc 0 T)).symm (t:ℝ)

set_option maxHeartbeats 8000000 in
theorem cylinderProfile_phaseScaledTimeOperatorWithin_eq
    {T r : ℝ} (hT : 0 < T) (φ : SpaceTime → ℝ) {F : SpaceTime × ℝ → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Λ := I ×ˢ (univ : Set (Space × ℝ))
    let U := cylinderProfile F
    let a (z : ℝ × (Space × ℝ)) := fderivWithin ℝ φ S (z.1,z.2.1) (1,0)
    let Dt (z : ℝ × (Space × ℝ)) := derivWithin (fun s => U (s,z.2)) I z.1
    let Dθ (z : ℝ × (Space × ℝ)) := directional ((0,1):Space × ℝ) (fun x => U (z.1,x)) z.2
    DifferentiableOn ℝ F Ω →
    EqOn (cylinderProfile (phaseScaledTimeOperatorWithin S r φ F))
      (fun z => r • Dt z + a z • Dθ z) Λ := by
  intro I S Ω Λ U a Dt Dθ hF z hz
  let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  have hw : w ∈ Ω := ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  have hMapT : MapsTo (fun u : ℝ => ((u,z.2.1),z.2.2)) I Ω :=
    fun _ hs => ⟨⟨hs,mem_univ _⟩,mem_univ _⟩
  have hPathT : HasDerivWithinAt (fun u : ℝ => ((u,z.2.1),z.2.2)) ((1,0),0) I z.1 :=
    ((hasDerivWithinAt_id z.1 I).prodMk (hasDerivWithinAt_const z.1 I z.2.1)).prodMk
      (hasDerivWithinAt_const z.1 I z.2.2)
  have hD := (hF w hw).hasFDerivWithinAt
  have hTread : Dt z = fderivWithin ℝ F Ω w ((1,0),0) :=
    (hD.comp_hasDerivWithinAt z.1 hPathT hMapT).derivWithin (uniqueDiffOn_Icc hT z.1 hz.1)
  let L : (Space × ℝ) →L[ℝ] (SpaceTime × ℝ) :=
    ((inr ℝ ℝ Space).comp (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)
  have hPath : HasFDerivAt (fun x : Space × ℝ => ((z.1,x.1),x.2)) L z.2 := by
    have h := (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2.1).comp z.2 (fst ℝ Space ℝ).hasFDerivAt
    exact h.prodMk (snd ℝ Space ℝ).hasFDerivAt
  have hIn (x : Space × ℝ) : ((z.1,x.1),x.2) ∈ Ω := ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  have hDread : Dθ z = fderivWithin ℝ F Ω w (0,1) := by
    change fderiv ℝ (fun x => F ((z.1,x.1),x.2)) z.2 (0,1) = _
    exact congrArg (fun A : (Space × ℝ) →L[ℝ] E => A (0,1))
      (hD.comp_hasFDerivAt z.2 hPath (Filter.Eventually.of_forall hIn)).fderiv
  change r • (fderivWithin ℝ F Ω w) ((1,0),0)+a z • (fderivWithin ℝ F Ω w) (0,1) =
    r • Dt z+a z • Dθ z
  rw [hTread,hDread]

end ChaplyginBlowup.Acoustic
