import ChaplyginBlowup.AcousticSmoothNorms

/-! Uniform acoustic energy equivalence uses one spatial observation
slice and the original subsonic coefficient bounds. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz

/-- The coercive constants are chosen from the sound-speed bounds and
subsonic ratio before selecting the time slice or the acoustic fields. -/
theorem integrated_energy_constants_of_spatial {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
      ∀ {c p ψ : SpaceTime → ℝ} {v : SpaceTime → Space} (t : ℝ),
      (∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      let E (x : Space) := energy (c (t,x)) (v (t,x)) (gradient (fun y => ψ (t,y)) x) (p (t,x))
      Integrable E volume →
      ENNReal.ofReal k*(kineticL2 p ψ t)^2 ≤ ENNReal.ofReal (∫ x, E x) ∧
      ENNReal.ofReal (∫ x, E x) ≤ ENNReal.ofReal K*(kineticL2 p ψ t)^2 := by
  obtain ⟨k,K,hk,hK,hPt⟩ := uniform_energy h₀ h₁ hν hsub
  refine ⟨k,K,hk,hK,?_⟩
  intro c p ψ v t hB E hI
  let P (x : Space) := (p (t,x))^2+‖gradient (fun y => ψ (t,y)) x‖^2
  have hX (x : Space) : k*P x ≤ E x ∧ E x ≤ K*P x := by
    obtain ⟨h₁',h₂',h₃'⟩ := hB x
    simpa only [P,E,add_comm] using hPt (c (t,x)) (v (t,x)) (gradient (fun y => ψ (t,y)) x) (p (t,x)) h₁' h₂' h₃'
  have hE : ∀ᵐ x ∂volume, 0 ≤ E x := Eventually.of_forall fun x =>
    (mul_nonneg hk.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hX x).1
  rw [ofReal_integral_eq_lintegral_ofReal hI hE,kineticL2_squared,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ⟨lintegral_mono (fun x => by simpa only [ENNReal.ofReal_mul hk.le] using ENNReal.ofReal_le_ofReal (hX x).1),
    lintegral_mono (fun x => by simpa only [ENNReal.ofReal_mul hK.le] using ENNReal.ofReal_le_ofReal (hX x).2)⟩

end ChaplyginBlowup.Acoustic
