import ChaplyginBlowup.AcousticSourceSplit
import ChaplyginBlowup.AcousticFamilySourceNorm

/-! Split the higher-order sources at a common radial threshold before taking potentials, keeping the ℓ² norm of the whole family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A ι E D : Type*} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D]

def sourceHead (B : ℝ → ℝ) (k : ℝ) (J : ι × Space → E) (z : ι × Space) : E :=
  (min (B ‖z.2‖) k / B ‖z.2‖) • J z

def sourceTail (B : ℝ → ℝ) (k : ℝ) (J : ι × Space → E) (z : ι × Space) : E :=
  (max (B ‖z.2‖-k) 0 / B ‖z.2‖) • J z

private theorem componentNorm_smul {X : Type*} (u : A → X → E) (x : X)
    (c : X → ℝ) (hc : 0 ≤ c x) :
    componentNorm (fun i z => c z • u i z) x = c x * componentNorm u x := by
  unfold componentNorm
  simp_rw [norm_smul, Real.norm_of_nonneg hc, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg (c x)),Real.sqrt_sq hc]

variable [MeasurableSpace ι]

theorem family_radial_source_split_norms (τ : Measure ι) {B : ℝ → ℝ} {k a : ℝ}
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hB : ∀ r, 0 ≤ B r) (hm : AntitoneOn B (Ioi 0))
    (U : ι × Space → D) (J : A → ι × Space → E)
    (hJ : ∀ z, componentNorm J z ≤ a*B ‖z.2‖*‖U z‖) :
    let H (i : A) := sourceHead B k (J i)
    let W (i : A) := sourceTail B k (J i)
    (∀ i z, H i z+W i z = J i z) ∧
    ordinaryNorm τ (componentNorm H) ≤ ENNReal.ofReal (a*k) * ordinaryNorm τ U ∧
    sourceNorm τ (componentNorm W) ≤
      (2 * ENNReal.ofReal a * eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
        localEnergy τ U := by
  intro H W
  have hF : ∀ z, ‖componentNorm J z‖ ≤ a*B ‖z.2‖*‖U z‖ := by
    intro z
    rw [Real.norm_of_nonneg (componentNorm_nonneg J z)]
    exact hJ z
  have hH : componentNorm H = sourceHead B k (componentNorm J) := by
    funext z
    exact componentNorm_smul J z (fun z => min (B ‖z.2‖) k / B ‖z.2‖)
      (div_nonneg (le_min (hB _) hk) (hB _))
  have hW : componentNorm W = sourceTail B k (componentNorm J) := by
    funext z
    exact componentNorm_smul J z (fun z => max (B ‖z.2‖-k) 0 / B ‖z.2‖)
      (div_nonneg (le_max_right ..) (hB _))
  refine ⟨fun i z => (radial_source_split hk hB (J i) (fun z => ‖U z‖)
    (fun z => (norm_le_componentNorm J i z).trans (hJ z)) z).1,?_⟩
  rw [hH,hW]
  exact radial_source_split_norms τ hk ha hB hm U (componentNorm J) hF

private theorem norm_fraction_smul_le {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hle : q ≤ b) (u : E) :
    ‖(q/b) • u‖ ≤ ‖u‖ := by
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hq hb)]
  have hfrac : q/b ≤ 1 := by
    rcases eq_or_lt_of_le hb with h | h
    · rw [← h,div_zero]
      exact zero_le_one
    · exact (div_le_one h).2 hle
  exact (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)).trans_eq (one_mul _)

theorem sourceHead_norm_le {B : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hB : ∀ r, 0 ≤ B r)
    (J : ι × Space → E) (z : ι × Space) : ‖sourceHead B k J z‖ ≤ ‖J z‖ :=
  norm_fraction_smul_le (hB _) (le_min (hB _) hk) (min_le_left _ _) _

theorem sourceTail_norm_le {B : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hB : ∀ r, 0 ≤ B r)
    (J : ι × Space → E) (z : ι × Space) : ‖sourceTail B k J z‖ ≤ ‖J z‖ :=
  norm_fraction_smul_le (hB _) (le_max_right ..) (max_le (sub_le_self _ hk) (hB _)) _

theorem sourceHead_meas {B : ℝ → ℝ} (hB : Measurable (fun z : ι × Space => B ‖z.2‖))
    (k : ℝ) {μ : Measure (ι × Space)} {J : ι × Space → E} (hJ : AEStronglyMeasurable J μ) :
    AEStronglyMeasurable (sourceHead B k J) μ :=
  (((hB.min measurable_const).div hB).aestronglyMeasurable).smul hJ

theorem sourceTail_meas {B : ℝ → ℝ} (hB : Measurable (fun z : ι × Space => B ‖z.2‖))
    (k : ℝ) {μ : Measure (ι × Space)} {J : ι × Space → E} (hJ : AEStronglyMeasurable J μ) :
    AEStronglyMeasurable (sourceTail B k J) μ :=
  ((((hB.sub measurable_const).max measurable_const).div hB).aestronglyMeasurable).smul hJ

end ChaplyginBlowup.Acoustic
