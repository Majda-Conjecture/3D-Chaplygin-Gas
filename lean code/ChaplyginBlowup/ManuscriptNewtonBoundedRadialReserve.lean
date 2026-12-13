import ChaplyginBlowup.ManuscriptNewtonTrialRadialEnvelope
import ChaplyginBlowup.BoundedManuscriptRadialEnvelope
import ChaplyginBlowup.AcousticWeightedSourceCost

/-! Retain half of the prepared radial reserve on the same trial
state, with a bounded profile and the fourth-norm moment. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

theorem exists_preparedNewtonTrial_bounded_radialReserve {T a R δ L ε η Qmax : ℝ}
    (hT : 0 < T) (ha : 1 < a) (hR : 0 < R) (hTR : T ≤ R)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hη : 0 ≤ η) (hηε : η ≤ ε)
    (hQ : ε^(4/3:ℝ) ≤ Qmax)
    (c₀ c : SpaceTime → ℝ) (v₀ v : SpaceTime → Space)
    (B : ℝ → ℝ) (hB : Measurable B) (hBM : AntitoneOn B (Ioi 0)) (hB₀ : ∀ r, 0 ≤ B r)
    (hBase : ∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c₀ v₀ (t,x) i ≤ B ‖x‖)
    (hTrial : ∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ L)
    (hDiff : ∀ t ∈ Ioo 0 T, ∀ x, conjugatingWeight a R x *
      ‖newtonFirstOrderCoefficients c v (t,x)-newtonFirstOrderCoefficients c₀ v₀ (t,x)‖ ≤ δ)
    (hSmall : δ*(R*(1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ))) ≤ η/2) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let M (A : ℝ → ℝ) := eLpNorm A 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm A 4 μ
    M B ≤ ENNReal.ofReal (ε-η) →
    ∃ A : ℝ → ℝ, Measurable A ∧ AntitoneOn A (Ioi 0) ∧ (∀ r, 0 ≤ A r) ∧ (∀ r, A r ≤ L) ∧
      (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ A ‖x‖) ∧
      M A ≤ ENNReal.ofReal (ε-η/2) ∧
      T*(eLpNorm A 4 μ).toReal^(4/3:ℝ) ≤ Qmax := by
  intro μ M hReserve
  let B' := B+δ • radialPowerEnvelope a R
  obtain ⟨hMeas,hMono,hPos,hBound,hBudget⟩ :=
    preparedNewtonTrial_radial_envelope hT.le ha hR hTR hδ c₀ c v₀ v B hB hBM hB₀ hBase hDiff
  obtain ⟨A,hA,hAM,hA₀,hAmax,hAL,hLift⟩ :=
    exists_bounded_physical_radial_envelope (B := B') hMeas hMono
      (fun r _ => hPos r) hL
  have hHalf : M A ≤ ENNReal.ofReal (ε-η/2) := by
    calc
      _ ≤ M B' := add_le_add (hAL 1) (mul_le_mul_of_nonneg_left (hAL 4) (by positivity))
      _ ≤ M B+ENNReal.ofReal (δ*(R*(1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ)))) := hBudget
      _ ≤ ENNReal.ofReal (ε-η)+ENNReal.ofReal (η/2) :=
        add_le_add hReserve (ENNReal.ofReal_le_ofReal hSmall)
      _ = _ := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hηε) (div_nonneg hη zero_le_two)]
        congr 1
        ring
  have hFull := hHalf.trans (ENNReal.ofReal_le_ofReal (by linarith only [hη] : ε-η/2 ≤ ε))
  have hNorm := radial_acousticMoment_le_of_small_envelope hT (hη.trans hηε) A hFull
  refine ⟨A,hA,hAM,hA₀,hAmax,?_,hHalf,hNorm.2.trans hQ⟩
  intro t ht x i
  exact hLift ‖x‖ _ (hTrial t ht x i) (fun _ => hBound t ht x i)

end ChaplyginBlowup.Acoustic
