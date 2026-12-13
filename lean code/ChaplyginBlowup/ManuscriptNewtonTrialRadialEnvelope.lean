import ChaplyginBlowup.PreparedPacketCorrectionEnvelope
import ChaplyginBlowup.NewtonRadialPowerBudget
import ChaplyginBlowup.AcousticOriginalResidualIdentity
import Mathlib.Data.Fin.VecNotation

/-! The derivatives and the mass residual of a trial have one radial
envelope, whose added integral is linear in the original weight radius. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

/-- The first-order quantities that share the manuscript's radial envelope. -/
def newtonFirstOrderCoefficients (c : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) : Fin 6 → ℝ :=
  let γ := relativeMassResidual (fun y => (c y)⁻¹) v z
  ![|timePartial c z|, ‖fderiv ℝ v z (1,0)‖, ‖fderiv ℝ (fun y => c (z.1,y)) z.2‖,
    ‖velocityJacobian v z‖, |γ|, 2*‖velocityJacobian v z‖+|γ|]

theorem newtonFirstOrderCoefficients_nonnegative (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) (i : Fin 6) : 0 ≤ newtonFirstOrderCoefficients c v z i := by
  fin_cases i <;> simp [newtonFirstOrderCoefficients]
  positivity

theorem preparedNewtonTrial_radial_envelope {T a R δ : ℝ}
    (hT : 0 ≤ T) (ha : 1 < a) (hR : 0 < R) (hTR : T ≤ R) (hδ : 0 ≤ δ)
    (c₀ c : SpaceTime → ℝ) (v₀ v : SpaceTime → Space)
    (B : ℝ → ℝ) (hB : Measurable B) (hMono : AntitoneOn B (Ioi 0)) (hB₀ : ∀ r, 0 ≤ B r)
    (hBase : ∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c₀ v₀ (t,x) i ≤ B ‖x‖)
    (hPerturb : ∀ t ∈ Ioo 0 T, ∀ x, conjugatingWeight a R x*
      ‖newtonFirstOrderCoefficients c v (t,x)-newtonFirstOrderCoefficients c₀ v₀ (t,x)‖ ≤ δ) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let M (B : ℝ → ℝ) := eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ
    let B' := B+δ • radialPowerEnvelope a R
    Measurable B' ∧ AntitoneOn B' (Ioi 0) ∧ (∀ r, 0 ≤ B' r) ∧
      (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ B' ‖x‖) ∧
      M B' ≤ M B+ENNReal.ofReal (δ*(R*(1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ)))) := by
  intro μ M B'
  let g := newtonFirstOrderCoefficients c₀ v₀
  let w := newtonFirstOrderCoefficients c v-g
  have hG (t : ℝ) (ht : t ∈ Ioo 0 T) x : ‖g (t,x)‖ ≤ B ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (hB₀ ‖x‖)).mpr
    intro i
    rw [Real.norm_of_nonneg (newtonFirstOrderCoefficients_nonnegative c₀ v₀ (t,x) i)]
    exact hBase t ht x i
  have hW (t : ℝ) (ht : t ∈ Ioo 0 T) x : conjugatingWeight a R x*‖w (t,x)‖ ≤ δ :=
    hPerturb t ht x
  have ha₀ := zero_le_one.trans ha.le
  have h := preparedPacket_radialBudget_add_weightedCorrection ha₀ hR hδ B hB hMono hB₀ g w hG hW
  rcases h with ⟨hM,hBM,hNonneg,hField,hBudget⟩
  have hEq : g+w = newtonFirstOrderCoefficients c v := by
    dsimp only [w]
    abel
  have hNew (t : ℝ) (ht : t ∈ Ioo 0 T) x : ‖newtonFirstOrderCoefficients c v (t,x)‖ ≤ B' ‖x‖ :=
    hEq ▸ hField t ht x
  have hRnorm := radialPowerEnvelope_inverseBudget_le ha hT hR hTR
  have hB' : M B' ≤ M B+ENNReal.ofReal (δ*(R*(1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ)))) := by
    rw [ENNReal.ofReal_mul hδ]
    exact hBudget.trans (add_le_add le_rfl (mul_le_mul_right hRnorm _))
  refine ⟨hM,hBM,hNonneg,?_,hB'⟩
  intro t ht x i
  have hi := (pi_norm_le_iff_of_nonneg (hNonneg ‖x‖)).mp (hNew t ht x) i
  rwa [Real.norm_of_nonneg (newtonFirstOrderCoefficients_nonnegative c v (t,x) i)] at hi

end ChaplyginBlowup.Acoustic
