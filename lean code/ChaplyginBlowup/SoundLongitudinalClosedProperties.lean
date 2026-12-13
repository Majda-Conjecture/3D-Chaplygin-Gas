import ChaplyginBlowup.SoundProfileClosedSupport
import ChaplyginBlowup.LocalSoundLongitudinal

/-! The same normalized angular primitive yields the longitudinal
profile at both closed time faces with the same spatial support. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 12000000 in
theorem closedLongitudinalProfile_properties {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {c : SpaceTime → ℝ} {m : SpaceTime → Space} {R : SoundProfile} {K : Set Space} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P (w : SpaceTime × ℝ) := -phaseAcousticInverse (c w.1) (m w.1)
      (normalizedPrimitive p (fun θ => R (w.1,θ)) w.2)
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, c z ≠ 0) → (∀ z ∈ S, m z ≠ 0) → ContDiffOn ℝ ∞ R Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    (∀ t ∈ I, ∀ x ∉ K, ∀ θ, R ((t,x),θ) = 0) →
    ContDiffOn ℝ ∞ P Ω ∧
    (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0) ∧
    (∀ t ∈ I, ∀ x ∉ K, ∀ θ, P ((t,x),θ) = 0) := by
  intro I S Ω P hc hm hc₀ hm₀ hR hPeriod hOff
  have hP : ContDiffOn ℝ ∞ P Ω := longitudinalPrimitive_contDiffOn hT hp.le hc hm hc₀ hm₀ hR
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSub : O ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hOS Subset.rfl
  obtain ⟨W,_,hW,hWper,_⟩ := exists_longitudinalProfile_on_open hp hO (hc.mono hOS) (hm.mono hOS)
    (fun z hz => hc₀ z (hOS hz)) (fun z hz => hm₀ z (hOS hz)) (hR.mono hSub)
    (fun z hz => (hPeriod z (hOS hz)).1) (fun z hz => (hPeriod z (hOS hz)).2)
  have hOpen (z : SpaceTime) (hz : z ∈ O) : Function.Periodic (fun θ => P (z,θ)) p ∧
      averageOf p (fun θ => P (z,θ)) = 0 := by
    have he : W = P := hW
    rw [← he]
    exact ⟨(hWper z hz).1,(hWper z hz).2.1⟩
  refine ⟨hP,closedProfileSlab_periodic_and_mean hT hp.le hP.continuousOn hOpen,?_⟩
  intro t ht x hx θ
  change -phaseAcousticInverse (c (t,x)) (m (t,x))
    (normalizedPrimitive p (fun α => R ((t,x),α)) θ) = 0
  have hSlice : (fun α => R ((t,x),α)) = (fun _ => (0:SoundState)) := funext (hOff t ht x hx)
  have hPrimitive : normalizedPrimitive p (fun _ => (0:SoundState)) θ = 0 := by
    simp only [normalizedPrimitive,averageOf,intervalIntegral.integral_zero,smul_zero,sub_zero]
  have hInverse : phaseAcousticInverse (c (t,x)) (m (t,x)) 0 = 0 := by
    apply Prod.ext <;>
      simp only [phaseAcousticInverse,Prod.fst_zero,Prod.snd_zero,neg_zero,zero_div,zero_smul,inner_zero_right]
  rw [hSlice,hPrimitive,hInverse,neg_zero]

end ChaplyginBlowup.Acoustic
