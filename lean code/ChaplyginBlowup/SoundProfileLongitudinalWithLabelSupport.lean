import ChaplyginBlowup.SoundLongitudinalProfile
import ChaplyginBlowup.SoundProfileExpansion
import ChaplyginBlowup.ClosedParameterIntegral

/-! Take the actual acoustic primitive of the supported longitudinal
remainder. The symbol only needs to be invertible on its label support. -/

noncomputable section

open Set Filter InnerProductSpace
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 5100000 in
theorem longitudinalProfile_on_closedSlab_with_labelSupport {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    (c : SpaceTime → ℝ) (m X Y : SpaceTime → Space) (R : SoundProfile) {K : Set Space} (hK : IsClosed K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P (w : SpaceTime × ℝ) := longitudinalProfile p (c w.1) (m w.1) (fun θ => R (w.1,θ)) w.2
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ m S → ContinuousOn Y S → ContDiffOn ℝ ∞ R Ω →
    (∀ t ∈ I, ∀ x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ K, c (t,X (t,y)) ≠ 0 ∧ m (t,X (t,y)) ≠ 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    (∀ t ∈ I, ∀ y ∈ K, ∀ θ, ∃ b : ℝ, (R ((t,X (t,y)),θ)).fst = b • m (t,X (t,y))) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, R ((t,X (t,y)),θ) = 0) →
    ContDiffOn ℝ ∞ P Ω ∧
    (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0 ∧
      ∀ θ, (∃ b : ℝ, (P (z,θ)).fst = b • m z) ∧
        (-c z) • soundExchange (m z) (deriv (fun β => P (z,β)) θ)+R (z,θ) = 0) ∧
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, P ((t,X (t,y)),θ) = 0) := by
  intro I S Ω P hc hm hY hR hXY hNz hPer hLong hOff
  have hRzero (z : SpaceTime) (hz : z ∈ S) (hy : Y z ∉ K) (θ : ℝ) : R (z,θ) = 0 := by
    rcases z with ⟨t,x⟩
    have h := hOff t hz.1 (Y (t,x)) hy θ
    rwa [(hXY t hz.1 x).2] at h
  have hPzero (z : SpaceTime) (hz : z ∈ S) (hy : Y z ∉ K) (θ : ℝ) : P (z,θ) = 0 :=
    longitudinalProfile_eq_zero_of_source_eq_zero p (c z) (m z) (hRzero z hz hy) θ
  have hNonzero (z : SpaceTime) (hz : z ∈ S) (hy : Y z ∈ K) : c z ≠ 0 ∧ m z ≠ 0 := by
    rcases z with ⟨t,x⟩
    have h := hNz t hz.1 (Y (t,x)) hy
    rwa [(hXY t hz.1 x).2] at h
  have hLong' (z : SpaceTime) (hz : z ∈ S) (hy : Y z ∈ K) (θ : ℝ) :
      ∃ b : ℝ, (R (z,θ)).fst = b • m z := by
    rcases z with ⟨t,x⟩
    have h := hLong t hz.1 (Y (t,x)) hy θ
    rwa [(hXY t hz.1 x).2] at h
  let U (w : SpaceTime × ℝ) := normalizedPrimitive p (fun θ => R (w.1,θ)) w.2
  have hU : ContDiffOn ℝ ∞ U Ω := normalizedPrimitive_contDiffOn_product
    (isClosed_Icc.prod isClosed_univ) ((convex_Icc _ _).prod convex_univ)
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hp.le hR
  have hc' : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => c w.1) Ω :=
    hc.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hm' : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => m w.1) Ω :=
    hm.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hY' : ContinuousOn (fun w : SpaceTime × ℝ => Y w.1) Ω :=
    hY.comp continuous_fst.continuousOn (fun _ hw => hw.1)
  let D (w : SpaceTime × ℝ) := c w.1*‖m w.1‖^2
  have hD : ContDiffOn ℝ ∞ D Ω := hc'.mul ((contDiff_norm_sq ℝ).comp_contDiffOn hm')
  have hP : ContDiffOn ℝ ∞ P Ω := by
    intro w hw
    by_cases hy : Y w.1 ∈ K
    · obtain ⟨hc₀,hm₀⟩ := hNonzero w.1 hw.1 hy
      have hDen : D w ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm₀))
      have hSmooth := ((((hU.snd w hw).neg.div (hD w hw) hDen).smul (hm' w hw)).prodMk
        ((((hm'.inner ℝ hU.fst) w hw).neg).div (hD w hw) hDen)).neg
      have hEq : P = fun v => -((-((U v).snd)/D v) • m v.1,-inner ℝ (m v.1) (U v).fst/D v) := by
        funext v
        exact longitudinalProfile_eq _ _ _ _ _
      rw [hEq]
      exact hSmooth
    · have hLoc : ∀ᶠ z in 𝓝[Ω] w, Y z.1 ∉ K := (hY' w hw).eventually
        (hK.isOpen_compl.mem_nhds (show Y w.1 ∈ Kᶜ from hy))
      have hs : ∀ᶠ z in 𝓝[Ω] w, z ∈ Ω := self_mem_nhdsWithin
      have hEq : P =ᶠ[𝓝[Ω] w] fun _ => (0:SoundState) :=
        (hs.and hLoc).mono fun z hz => hPzero z.1 hz.1.1 hz.2 z.2
      exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem hEq hw
  refine ⟨hP,?_,?_⟩
  · intro z hz
    by_cases hy : Y z ∈ K
    · obtain ⟨hc₀,hm₀⟩ := hNonzero z hz hy
      have hSlice : Continuous (fun θ : ℝ => R (z,θ)) := continuousOn_univ.mp
        (hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ _ => ⟨hz,mem_univ θ⟩))
      obtain ⟨B,hB⟩ := ((hPer z hz).1.isBounded_of_continuous hp.ne' hSlice).exists_norm_le
      obtain ⟨hper,havg,he⟩ := longitudinalProfile_slice hc₀ hm₀ hp hSlice (hPer z hz).1
        (hPer z hz).2 (hLong' z hz hy) (fun θ => hB _ (mem_range_self θ))
      exact ⟨hper,havg,fun θ => ⟨(he θ).1,(he θ).2.2.1⟩⟩
    · have hP₀ : (fun θ => P (z,θ)) = fun _ : ℝ => (0:SoundState) := funext (hPzero z hz hy)
      rw [hP₀]
      refine ⟨fun _ => rfl,by simp [averageOf],fun θ => ?_⟩
      refine ⟨⟨0,by simp [hPzero z hz hy θ]⟩,?_⟩
      simp [hRzero z hz hy θ,soundExchange]
  · intro t ht y hy θ
    apply hPzero (t,X (t,y)) ⟨ht,mem_univ _⟩
    rwa [(hXY t ht y).1]

end ChaplyginBlowup.Acoustic
