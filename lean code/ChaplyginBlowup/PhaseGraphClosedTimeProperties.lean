import ChaplyginBlowup.PhaseGraphClosedTimeJets

/-! Periodicity and spatial support are preserved before evaluation
of the scaled time derivatives on the physical phase graph. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem phaseScaledTimeOperatorWithin_periodic {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    {p r : ℝ} (φ : SpaceTime → ℝ) {F : SpaceTime × ℝ → E}
    (hF : DifferentiableOn ℝ F (S ×ˢ (univ : Set ℝ)))
    (hPer : ∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p) :
    ∀ z ∈ S, Function.Periodic (fun θ => phaseScaledTimeOperatorWithin S r φ F (z,θ)) p := by
  let Ω := S ×ˢ (univ : Set ℝ)
  let a : SpaceTime × ℝ := (0,p)
  let G (w : SpaceTime × ℝ) := w+a
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have hMap : MapsTo G Ω Ω := fun w hw => by
    change (w.1+0,w.2+p) ∈ Ω
    exact ⟨by simpa only [add_zero] using hw.1,mem_univ _⟩
  have hEq : EqOn (F ∘ G) F Ω := by
    intro w hw
    change F (w.1+0,w.2+p) = F w
    rw [add_zero]
    exact hPer w.1 hw.1 w.2
  intro z hz θ
  let w : SpaceTime × ℝ := (z,θ)
  have hw : w ∈ Ω := ⟨hz,mem_univ _⟩
  have hG : HasFDerivWithinAt G (ContinuousLinearMap.id ℝ (SpaceTime × ℝ)) Ω w :=
    ((hasFDerivAt_id w).add_const a).hasFDerivWithinAt
  have hD := ((hF (G w) (hMap hw)).hasFDerivWithinAt.comp w hG hMap).fderivWithin (hΩ w hw)
  rw [fderivWithin_congr' hEq hw,comp_id] at hD
  have hShift : G w = (z,θ+p) := by simp [G,w,a]
  rw [hShift] at hD
  change phaseScaledTimeOperatorWithin S r φ F (z,θ+p) =
    phaseScaledTimeOperatorWithin S r φ F (z,θ)
  have hChange : fderivWithin ℝ F (S ×ˢ (univ : Set ℝ)) (z,θ) =
      fderivWithin ℝ F (S ×ˢ (univ : Set ℝ)) (z,θ+p) := hD
  simp only [phaseScaledTimeOperatorWithin,hChange]

theorem phaseScaledTimeOperatorWithin_zero_off {I : Set ℝ} {K : Set Space} (hK : IsClosed K)
    (r : ℝ) (φ : SpaceTime → ℝ) {F : SpaceTime × ℝ → E} :
    let S := I ×ˢ (univ : Set Space)
    (∀ t ∈ I, ∀ x ∉ K, ∀ θ, F ((t,x),θ) = 0) →
    ∀ t ∈ I, ∀ x ∉ K, ∀ θ, phaseScaledTimeOperatorWithin S r φ F ((t,x),θ) = 0 := by
  intro S hF t ht x hx θ
  let Ω := S ×ˢ (univ : Set ℝ)
  let w : SpaceTime × ℝ := ((t,x),θ)
  let q (v : SpaceTime × ℝ) := v.1.2
  have hq : Continuous q := continuous_snd.comp continuous_fst
  have hNear : ∀ᶠ v : SpaceTime × ℝ in 𝓝[Ω] w, q v ∉ K := by
    have hmem : (Kᶜ : Set Space) ∈ 𝓝 (q w) := hK.isOpen_compl.mem_nhds hx
    exact ((hq.continuousAt.tendsto.eventually hmem).filter_mono nhdsWithin_le_nhds)
  have hEq : F =ᶠ[𝓝[Ω] w] 0 := by
    filter_upwards [self_mem_nhdsWithin,hNear] with v hv hn
    exact hF v.1.1 hv.1.1 v.1.2 hn v.2
  have hZ : fderivWithin ℝ F Ω w = 0 := by
    have he : F w = (0 : SpaceTime × ℝ → E) w := hF t ht x hx θ
    exact (hEq.fderivWithin_eq he).trans (by simp only [fderivWithin_zero,Pi.zero_apply])
  change r • (fderivWithin ℝ F Ω w) (((1,0),0):SpaceTime × ℝ)+
    (fderivWithin ℝ φ S w.1 (1,0)) • (fderivWithin ℝ F Ω w) (0,1) = 0
  simp only [hZ,zero_apply,smul_zero,add_zero]

theorem phaseScaledTimeOperatorWithin_iterate_properties {I : Set ℝ} {K : Set Space}
    (hK : IsClosed K) {p r : ℝ} {φ : SpaceTime → ℝ} {F : SpaceTime × ℝ → E} (n : ℕ) :
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    UniqueDiffOn ℝ S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p) →
    (∀ t ∈ I, ∀ x ∉ K, ∀ θ, F ((t,x),θ) = 0) →
    let G := ((phaseScaledTimeOperatorWithin S r φ)^[n]) F
    ContDiffOn ℝ ∞ G Ω ∧ (∀ z ∈ S, Function.Periodic (fun θ => G (z,θ)) p) ∧
      ∀ t ∈ I, ∀ x ∉ K, ∀ θ, G ((t,x),θ) = 0 := by
  intro S Ω hS hφ hF hPer hOff G
  induction n with
  | zero => exact ⟨hF,hPer,hOff⟩
  | succ n ih =>
    dsimp only [G] at *
    rw [Function.iterate_succ_apply']
    exact ⟨phaseScaledTimeOperatorWithin_smooth hS r hφ ih.1,
      phaseScaledTimeOperatorWithin_periodic hS (r := r) φ (ih.1.differentiableOn (by simp)) ih.2.1,
      phaseScaledTimeOperatorWithin_zero_off hK r φ ih.2.2⟩

end ChaplyginBlowup.Acoustic
