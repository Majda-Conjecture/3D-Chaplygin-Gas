import ChaplyginBlowup.AcousticLocalization

/-! Localize the distributional equations on the open time interval by cutting off only the test functions. No differentiability of the unknowns is required. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic

def balanceTest (u : SpaceTime → ℝ) (A : SpaceTime → Space) (b φ : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  u z * timePartial φ z - ⟪A z,spatialGradient φ z⟫ + b z * φ z

/-- Weak form of ∂ₜu = div A + b. Integrability is included for every test. -/
def WeakBalanceOn (I : Set ℝ) (u : SpaceTime → ℝ) (A : SpaceTime → Space) (b : SpaceTime → ℝ) : Prop :=
  ∀ φ : SpaceTime → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Prod.fst ⁻¹' I →
    Integrable (balanceTest u A b φ) volume ∧ (∫ z, balanceTest u A b φ z) = 0

theorem WeakBalanceOn.cut {I : Set ℝ} {u b : SpaceTime → ℝ} {A : SpaceTime → Space}
    (h : WeakBalanceOn I u A b) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    WeakBalanceOn I (cutField χ u) (fun z => χ z.2 • A z)
      (fun z => χ z.2 * b z - ⟪gradient χ z.2,A z⟫) := by
  intro φ hφ hK hI
  have hc : ContDiff ℝ ∞ (cutField χ φ) := (hχ.comp contDiff_snd).mul hφ
  have hs : tsupport (cutField χ φ) ⊆ tsupport φ := tsupport_mul_subset_right
  have w := h (cutField χ φ) hc (hK.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hI)
  have eqn : balanceTest u A b (cutField χ φ) =
      balanceTest (cutField χ u) (fun z => χ z.2 • A z) (fun z => χ z.2*b z - ⟪gradient χ z.2,A z⟫) φ := by
    funext ⟨t,x⟩
    dsimp only [balanceTest]
    rw [timePartial_cut hχ hφ,spatialGradient_cut hχ hφ]
    simp only [cutField,inner_add_right,real_inner_smul_right,real_inner_smul_left]
    rw [real_inner_comm (gradient χ x) (A (t,x))]
    ring
  rwa [eqn] at w

def localizedGradient (χ : Space → ℝ) (ψ : SpaceTime → ℝ) (q : SpaceTime → Space) (z : SpaceTime) : Space :=
  χ z.2 • q z + ψ z • gradient χ z.2

/-- Localized acoustic equations with their physical flux. The extra flux
a ψ ∇χ is kept in divergence form, which makes sense already for weak solutions. -/
theorem weak_acoustic_cut {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v q : SpaceTime → Space}
    (hP : WeakBalanceOn I p (fun z => vectorFlux (c z) (v z) (q z) (p z)) G)
    (hΨ : WeakBalanceOn I ψ 0 (fun z => scalarFlux (c z) (v z) (q z) (p z) + f z))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    WeakBalanceOn I (cutField χ p)
      (fun z => vectorFlux (c z) (v z) (localizedGradient χ ψ q z) (cutField χ p z) -
        ((c z)⁻¹ * ψ z) • gradient χ z.2)
      (fun z => χ z.2 * G z - ⟪gradient χ z.2, vectorFlux (c z) (v z) (q z) (p z)⟫) ∧
    WeakBalanceOn I (cutField χ ψ) 0 (fun z => scalarFlux (c z) (v z) (localizedGradient χ ψ q z)
      (cutField χ p z) + cutPotentialSource χ ψ f v z) := by
  have hF : (fun z => vectorFlux (c z) (v z) (localizedGradient χ ψ q z) (cutField χ p z) -
      ((c z)⁻¹ * ψ z) • gradient χ z.2) = (fun z => χ z.2 • vectorFlux (c z) (v z) (q z) (p z)) := by
    funext z
    simp only [vectorFlux,localizedGradient,cutField,smul_sub,smul_add,smul_smul]
    module
  have hb : (fun z => scalarFlux (c z) (v z) (localizedGradient χ ψ q z) (cutField χ p z) + cutPotentialSource χ ψ f v z) =
      (fun z => χ z.2 * (scalarFlux (c z) (v z) (q z) (p z) + f z)) := by
    funext z
    simp only [scalarFlux,localizedGradient,cutField,cutPotentialSource,inner_add_right,real_inner_smul_right]
    ring
  rw [hF,hb]
  refine ⟨hP.cut hχ,?_⟩
  change WeakBalanceOn I (cutField χ ψ) (fun _ : SpaceTime => (0:Space)) _
  simpa only [Pi.zero_apply,smul_zero,inner_zero_right,sub_zero] using hΨ.cut hχ

end ChaplyginBlowup.Acoustic
