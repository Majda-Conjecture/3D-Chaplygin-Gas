import ChaplyginBlowup.AcousticContinuousPotential
import Mathlib.MeasureTheory.Function.Holder

/-! Multiplication by the same compact cutoff on the genuine pressure and
homogeneous potential traces, including both time endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- The same cutoff on the physical slice at every closed time is a
continuous L² trace, by the spatial Hölder multiplier. -/
theorem exists_cutoffTrace {T : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderTriple p q 2] {χ : Space → ℝ} (hχ : MemLp χ p (volume : Measure Space))
    (U : Trace T (Lp ℝ q (volume : Measure Space))) :
    ∃ W : Trace T ScalarL2, ∀ t : Icc (0:ℝ) T,
      (W t : Space → ℝ) =ᵐ[volume] fun x => χ x*U t x := by
  let L : Lp ℝ q (volume : Measure Space) →L[ℝ] ScalarL2 :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure Space) p q 2 (hχ.toLp χ)
  refine ⟨⟨fun t => L (U t),L.continuous.comp U.continuous⟩,?_⟩
  intro t
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hχ.toLp χ) (U t),hχ.coeFn_toLp]
    with x h₁ h₂
  change L (U t) x = (hχ.toLp χ) x*U t x at h₁
  exact h₁.trans (congrArg (·*U t x) h₂)

/-- The compactly localized actual potential on the closed slab is in
L² continuously, using its L⁶ norm with the actual L³ cutoff. -/
theorem exists_potentialCutoffTrace {T : ℝ} {χ : Space → ℝ}
    (hχ : MemLp χ 3 (volume : Measure Space)) (U : Trace T Potential) :
    ∃ W : Trace T ScalarL2, ∀ t : Icc (0:ℝ) T,
      (W t : Space → ℝ) =ᵐ[volume] fun x => χ x*U t x := by
  let _ : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : ENNReal.HolderTriple 3 6 2 := ⟨by
    have h₃ : (3:ℝ≥0) ≠ 0 := by norm_num
    have h₆ : (6:ℝ≥0) ≠ 0 := by norm_num
    have h₂ : (2:ℝ≥0) ≠ 0 := by norm_num
    have h : (3:ℝ≥0)⁻¹+6⁻¹=2⁻¹ := by
      apply NNReal.eq
      push_cast
      norm_num
    simpa only [ENNReal.coe_add,ENNReal.coe_inv h₃,ENNReal.coe_inv h₆,ENNReal.coe_inv h₂,
      ENNReal.coe_ofNat] using congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) h⟩
  exact exists_cutoffTrace hχ U

/-- The pressure cutoff uses the same pressure trace and bounded spatial
cutoff. There is no new end datum on the observation slab. -/
theorem exists_pressureCutoffTrace {T : ℝ} {χ : Space → ℝ}
    (hχ : MemLp χ ⊤ (volume : Measure Space)) (U : Trace T ScalarL2) :
    ∃ W : Trace T ScalarL2, ∀ t : Icc (0:ℝ) T,
      (W t : Space → ℝ) =ᵐ[volume] fun x => χ x*U t x := by
  let _ : Fact (1 ≤ (⊤:ℝ≥0∞)) := ⟨le_top⟩
  exact exists_cutoffTrace hχ U

/-- The physical pressure and homogeneous potential with the same compact
cutoff share one spatial support at every time, including both endpoints. -/
theorem exists_closed_acousticCutoffTraces {T : ℝ}
    (P : Trace T ScalarL2) (Ψ : Trace T Potential) {χ : Space → ℝ}
    (hχ : Continuous χ) (hK : HasCompactSupport χ) :
    ∃ W Z : Trace T ScalarL2,
      (∀ t : Icc (0:ℝ) T, (W t : Space → ℝ) =ᵐ[volume] fun x => χ x*P t x) ∧
      (∀ t : Icc (0:ℝ) T, (Z t : Space → ℝ) =ᵐ[volume] fun x => χ x*Ψ t x) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ tsupport χ → W t x = 0 ∧ Z t x = 0) := by
  obtain ⟨W,hW⟩ := exists_pressureCutoffTrace (hχ.memLp_of_hasCompactSupport hK) P
  obtain ⟨Z,hZ⟩ := exists_potentialCutoffTrace (hχ.memLp_of_hasCompactSupport hK) Ψ
  refine ⟨W,Z,hW,hZ,fun t => ?_⟩
  filter_upwards [hW t,hZ t] with x hw hz hx
  have he : χ x = 0 := by
    by_contra hn
    exact hx (subset_tsupport _ hn)
  simp only [hw,hz,he,zero_mul,and_self]

end ChaplyginBlowup.Acoustic
