import ChaplyginBlowup.PreparedPacketRadialIncrement
import ChaplyginBlowup.ManuscriptNewtonTrialRadialEnvelope

/-! A single envelope for the same packet's six first-order coefficients.
The interior is paid on the doubled packet radius and the exterior is
paid by the decay of the actual mean. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_radialCoefficientCover {T a R r A M : ℝ}
    (ha : 1 < a) (hR : 0 < R) (hr : 0 < r) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (c₀ c : SpaceTime → ℝ) (v₀ v : SpaceTime → Space)
    (B : ℝ → ℝ) (hB : Measurable B) (hBM : AntitoneOn B (Ioi 0)) (hB₀ : ∀ y, 0 ≤ B y)
    (hParent : ∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c₀ v₀ (t,x) i ≤ B ‖x‖) :
    let δ (z : SpaceTime) := newtonFirstOrderCoefficients c v z-newtonFirstOrderCoefficients c₀ v₀ z
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let budget (F : ℝ → ℝ) := eLpNorm F 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm F 4 μ
    let χ := (Iio (2*r)).indicator (fun _ : ℝ => (1:ℝ))
    let Δ := A • χ+M • radialPowerEnvelope a R
    let D := B+Δ
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, ‖x‖ ≤ r → ‖δ (t,x)‖ ≤ A) →
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, r < ‖x‖ → ‖δ (t,x)‖ ≤ M*radialPowerEnvelope a R ‖x‖) →
    Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ y, 0 ≤ D y) ∧
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ D ‖x‖) ∧
      budget D ≤ budget B+ENNReal.ofReal A*(ENNReal.ofReal (2*r)+
        (ENNReal.ofReal T)^(3/4:ℝ)*(ENNReal.ofReal (2*r))^(1/4:ℝ))+
        ENNReal.ofReal M*(ENNReal.ofReal (R*(1+(a-1)⁻¹))+
          (ENNReal.ofReal T)^(3/4:ℝ)*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))) := by
  intro δ μ budget χ Δ D hInside hOutside
  obtain ⟨hD,hDM,hD₀,hBudget⟩ := preparedPacket_radialIncrement_budget
    (T := T) (W := 2*r) ha hR hA hM B hB hBM hB₀
  refine ⟨hD,hDM,hD₀,?_,hBudget⟩
  intro t ht x i
  have hErr : ‖δ (t,x)‖ ≤ Δ ‖x‖ := by
    by_cases hx : ‖x‖ ≤ r
    · have hIn : ‖x‖ ∈ Iio (2*r) := by change ‖x‖ < 2*r; linarith only [hx,hr]
      have hTail : 0 ≤ M*radialPowerEnvelope a R ‖x‖ := mul_nonneg hM (radialPowerEnvelope_pos _ _ _).le
      exact (hInside t ht x hx).trans (by
        simp only [Δ,χ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,indicator_of_mem hIn,mul_one]
        exact le_add_of_nonneg_right hTail)
    · have hχ : 0 ≤ χ ‖x‖ := indicator_nonneg (fun _ _ => zero_le_one) _
      exact (hOutside t ht x (lt_of_not_ge hx)).trans (le_add_of_nonneg_left (mul_nonneg hA hχ))
  have hComp : δ (t,x) i ≤ ‖δ (t,x)‖ := by
    exact (le_abs_self _).trans (norm_le_pi_norm (δ (t,x)) i)
  calc
    _ = newtonFirstOrderCoefficients c₀ v₀ (t,x) i + δ (t,x) i := by
      dsimp only [δ,Pi.sub_apply]
      ring
    _ ≤ B ‖x‖+Δ ‖x‖ := add_le_add (hParent t ht x i) (hComp.trans hErr)
    _ = D ‖x‖ := rfl

end ChaplyginBlowup.Acoustic
