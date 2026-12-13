import ChaplyginBlowup.AcousticCutoffClosedTrace
import ChaplyginBlowup.AcousticCanonicalCutoffPotential

/-! The two physical terms in the localized acoustic gradient are the
same continuous L² trace throughout the closed observation slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 2100000 in
/-- The spatially localized weak gradient is a continuous L² path on the
original closed time slab, using the same potential and gradient traces. -/
theorem exists_acoustic_cutoffGradientTrace {T : ℝ}
    (Ψ : Trace T Potential) (Q : Trace T SpatialL2)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) :
    ∃ L : Trace T SpatialL2, ∀ t : Icc (0:ℝ) T,
      (L t : Space → Space) =ᵐ[volume] fun x => χ x • Q t x+Ψ t x • gradient χ x := by
  let _ : Fact (1 ≤ (⊤:ℝ≥0∞)) := ⟨le_top⟩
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
  have hχTop : MemLp χ ⊤ (volume : Measure Space) := hχ.continuous.memLp_of_hasCompactSupport hK
  have hgradK : HasCompactSupport (gradient χ) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by rw [gradient,fderiv_of_notMem_tsupport ℝ hn,map_zero])
  have hG : MemLp (gradient χ) 3 (volume : Measure Space) :=
    (smooth_gradient hχ).continuous.memLp_of_hasCompactSupport hgradK
  let M := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)
  let L : SpatialL2 →L[ℝ] SpatialL2 := M.holderL volume ⊤ 2 2 (hχTop.toLp χ)
  let N : Potential →L[ℝ] SpatialL2 := M.flip.holderL volume 3 6 2 (hG.toLp (gradient χ))
  refine ⟨⟨fun t => L (Q t)+N (Ψ t),(L.continuous.comp Q.continuous).add (N.continuous.comp Ψ.continuous)⟩,?_⟩
  intro t
  filter_upwards [Lp.coeFn_add (L (Q t)) (N (Ψ t)),M.coeFn_holder (r := 2) (hχTop.toLp χ) (Q t),
    M.flip.coeFn_holder (r := 2) (hG.toLp (gradient χ)) (Ψ t),hχTop.coeFn_toLp,hG.coeFn_toLp]
    with x hx hL hN hχx hGx
  change (L (Q t)+N (Ψ t)) x = _
  change L (Q t) x = (hχTop.toLp χ) x • Q t x at hL
  change N (Ψ t) x = Ψ t x • (hG.toLp (gradient χ)) x at hN
  rw [hx,Pi.add_apply,hL,hN,hχx,hGx]

end ChaplyginBlowup.Acoustic
