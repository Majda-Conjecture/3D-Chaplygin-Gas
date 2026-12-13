import ChaplyginBlowup.AcousticWeakCutPressureSource

/-! The actual two-source split of the weak acoustic equations on the
physical spatial cutoff. All cutoff terms enter the ordinary source. -/

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Cut off both original weak equations and preserve the ordinary and
annular source split. The pressure cutoff divergence is expanded using
only the true weak gradient of the same homogeneous potential. -/
theorem weak_acoustic_cut_mixed_sources {T : ℝ} {c G H f g : SpaceTime → ℝ}
    {v : SpaceTime → Space} {U : Variables ℝ}
    (hP : WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) (G+H))
    (hΨ : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+(f+g) z))
    (hU : U.Sobolev (timeMeasure T))
    (hQ : MemLp U.q 2 ((timeMeasure T).prod (volume : Measure Space)))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    let I := Ioo (0:ℝ) T
    let O : Set SpaceTime := Prod.fst ⁻¹' I
    let P := cutField χ U.p
    let Ψ := cutField χ U.potential
    let Q := localizedGradient χ U.potential U.q
    let A (z : SpaceTime) := vectorFlux (c z) (v z) (Q z) (P z)
    let B (z : SpaceTime) := χ z.2*(G+H) z-⟪gradient χ z.2,vectorFlux (c z) (v z) (U.q z) (U.p z)⟫
    ContDiffOn ℝ 1 c O → (∀ z ∈ O, c z ≠ 0) →
    LocallyIntegrableOn U.p O volume →
    (∀ i : Fin 3, LocallyIntegrableOn (fun z => A z i) O volume) →
    LocallyIntegrableOn B O volume →
    WeakBalanceOn I P A (cutPressureSourceOfWeakGradient χ c U G v+cutField χ H) ∧
    WeakBalanceOn I Ψ 0 (fun z => scalarFlux (c z) (v z) (Q z) (P z) +
      (cutPotentialSource χ U.potential f v+cutField χ g) z) := by
  intro I O P Ψ Q A B hc hn hp hA hB
  have h₁ := hP.cut_pressure_with_weakGradient hU hQ hχ hc hn hp hA hB
  have h₂ := (weak_acoustic_cut hP hΨ hχ).2
  have hEqG : cutPressureSourceOfWeakGradient χ c U (G+H) v =
      cutPressureSourceOfWeakGradient χ c U G v+cutField χ H := by
    funext z
    simp only [cutPressureSourceOfWeakGradient,cutField,Pi.add_apply]
    ring
  have hEqf : cutPotentialSource χ U.potential (f+g) v =
      cutPotentialSource χ U.potential f v+cutField χ g := by
    funext z
    simp only [cutPotentialSource,cutField,Pi.add_apply]
    ring
  rw [hEqG] at h₁
  rw [hEqf] at h₂
  exact ⟨h₁,h₂⟩

end ChaplyginBlowup.Acoustic
