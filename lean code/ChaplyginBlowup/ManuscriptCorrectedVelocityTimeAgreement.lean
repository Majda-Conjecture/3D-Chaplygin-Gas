import ChaplyginBlowup.LagrangianFlow
import ChaplyginBlowup.AcousticSymmetricCoefficient

/-! Read the two time layers of the same corrected physical velocity.
Uniqueness of the within derivative preserves both endpoint values. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem manuscriptCorrectedVelocity_timeRates_agree {T : ℝ} (hT : 0 < T)
    (v : SpaceTime → Space) (hv : ContDiff ℝ 2 v) (ζ : Fin 3 → ℝ → Space → AcousticFibre)
    (hTime : ∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t)
    (hBase : ∀ (t : Icc (0:ℝ) T) x, (ζ 0 t x).snd = v (t,x)) :
    let v₁ := directional (1,0) v
    let v₂ := directional (1,0) v₁
    (∀ (t : Icc (0:ℝ) T) x, (ζ 1 t x).snd = v₁ (t,x)) ∧
      ∀ (t : Icc (0:ℝ) T) x, (ζ 2 t x).snd = v₂ (t,x) := by
  intro v₁ v₂
  let I := Icc (0:ℝ) T
  let P := WithLp.sndL 2 ℝ ℝ Space
  have hDeriv (i : Fin 2) (t : ℝ) (x : Space) :
      HasDerivAt (fun s => (ζ i.castSucc s x).snd) (ζ i.succ t x).snd t :=
    P.hasFDerivAt.comp_hasDerivAt t (hTime i t x)
  have hOne (t : I) (x : Space) : (ζ 1 t x).snd = v₁ (t,x) := by
    have hNorm := uniqueDiffOn_Icc hT t t.property
    have hV : HasDerivWithinAt (fun s => v (s,x)) (v₁ (t,x)) I (t:ℝ) :=
      (hasDerivAt_timeSlice (z := (t,x)) (hv.differentiable (by norm_num) _)).hasDerivWithinAt
    have hEq (s : ℝ) (hs : s ∈ I) : v (s,x) = (ζ 0 s x).snd := (hBase ⟨s,hs⟩ x).symm
    have h₀ := (hDeriv 0 t x).hasDerivWithinAt.congr_of_mem hEq t.property
    exact (h₀.derivWithin hNorm).symm.trans (hV.derivWithin hNorm)
  refine ⟨hOne,?_⟩
  intro t x
  have hv₁ : ContDiff ℝ 1 v₁ := contDiffOn_univ.mp
    ((hv.contDiffOn.fderiv_of_isOpen isOpen_univ (m := 1) (by norm_num)).clm_apply contDiffOn_const)
  have hNorm := uniqueDiffOn_Icc hT t t.property
  have hV : HasDerivWithinAt (fun s => v₁ (s,x)) (v₂ (t,x)) I (t:ℝ) :=
    (hasDerivAt_timeSlice (z := (t,x)) (hv₁.differentiable (by norm_num) _)).hasDerivWithinAt
  have hEq (s : ℝ) (hs : s ∈ I) : v₁ (s,x) = (ζ 1 s x).snd := (hOne ⟨s,hs⟩ x).symm
  have h₁ := (hDeriv 1 t x).hasDerivWithinAt.congr_of_mem hEq t.property
  exact (h₁.derivWithin hNorm).symm.trans (hV.derivWithin hNorm)

end ChaplyginBlowup.Acoustic
