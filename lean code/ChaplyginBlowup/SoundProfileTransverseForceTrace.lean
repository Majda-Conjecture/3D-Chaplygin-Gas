import ChaplyginBlowup.ClosedSlabTraceCurrying
import ChaplyginBlowup.SoundProfileLabelTransverseForce

/-! The force in the actual transverse equation, as a smooth family of
continuous paths on the same closed time interval. -/

noncomputable section

open Set Function
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Angle TimeSobolev

set_option maxHeartbeats 4500000 in
theorem exists_closedProfileTransverseForceTrace {T p : ℝ} (hT : 0 < T)
    (X m : SpaceTime → Space) (R : SoundProfile) {O K : Set Space} (hO : IsOpen O) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let L := O ×ˢ (univ : Set ℝ)
    let F (r : ℝ × (Space × ℝ)) := -phaseTransverse (m (r.1,X (r.1,r.2.1)))
      (R ((r.1,X (r.1,r.2.1)),r.2.2)).fst
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ R Ω →
    (∀ t ∈ I, ∀ y ∈ O, m (t,X (t,y)) ≠ 0) →
    (∀ z ∈ S, Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, R ((t,X (t,y)),θ) = 0) →
    ∃ f : Space × ℝ → Trace T Space,
      ContDiffOn ℝ ∞ f L ∧
      ContDiffOn ℝ ∞ (fun r : ℝ × (Space × ℝ) => traceExtension hT.le (f r.2) r.1) (I ×ˢ L) ∧
      (∀ x ∈ L, ∀ t : I, f x t = F (t,x)) ∧
      ∀ y ∈ O, Periodic (fun θ => f (y,θ)) p ∧
        (∀ t : I, averageOf p (fun θ => f (y,θ) t) = 0) ∧
        (∀ (t : I) θ, ⟪m (t,X (t,y)),f (y,θ) t⟫ = 0) ∧
        (y ∉ K → ∀ θ, f (y,θ) = 0) := by
  intro I S Ω L F hX hm hR hNonzero hMean hOff
  obtain ⟨hF,hPeriodic,hPerp,hSupport⟩ := profile_transverseForce_on_labels (p := p) X m R
    (U := O) (K := K) hX hm hR hNonzero hMean hOff
  have hL : IsOpen L := hO.prod isOpen_univ
  obtain ⟨f,hSmooth,hRead⟩ := exists_smooth_closedTrace_of_joint hT hL F hF
  have hRead' (y : Space) (hy : y ∈ O) (θ : ℝ) (t : I) : f (y,θ) t = F (t,(y,θ)) :=
    hRead (y,θ) ⟨hy,mem_univ θ⟩ t
  refine ⟨f,hSmooth,hF.congr ?_,hRead,fun y hy => ⟨?_,?_,?_,?_⟩⟩
  · intro r hr
    simpa only [traceExtension,projIcc_of_mem hT.le hr.1] using hRead r.2 hr.2 ⟨r.1,hr.1⟩
  · intro θ
    apply ContinuousMap.ext
    intro t
    rw [hRead' y hy (θ+p) t,hRead' y hy θ t]
    exact (hPeriodic t t.property y).1 θ
  · intro t
    have hEq : (fun θ => f (y,θ) t) = fun θ => F (t,(y,θ)) := funext (fun θ => hRead' y hy θ t)
    rw [hEq]
    exact (hPeriodic t t.property y).2
  · intro t θ
    rw [hRead' y hy θ t]
    exact hPerp t t.property y hy θ
  · intro hK θ
    apply ContinuousMap.ext
    intro t
    rw [hRead' y hy θ t]
    exact hSupport t t.property y hK θ

end ChaplyginBlowup.Acoustic
