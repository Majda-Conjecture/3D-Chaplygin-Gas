import ChaplyginBlowup.SpatialJetSupremum
import ChaplyginBlowup.CoordinateDerivativeTensors
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Conversion between coordinate words, used in the weighted
integration by parts, and the multilinear derivative norm used in
the partition formula for composition. -/

noncomputable section

open Filter Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_apply_axes_eq_coordinateJet {f : Space → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (w : Fin n → Fin 3) (x : Space) :
    iteratedFDeriv ℝ n f x (fun i => axis (w i)) = coordinateJet f (List.ofFn w) x :=
  iteratedFDeriv_apply_coordinateWord n w hf x

theorem norm_iteratedFDeriv_le_sum_coordinateJets {f : Space → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ∑ w : Fin n → Fin 3, ‖coordinateJet f (List.ofFn w) x‖ :=
  norm_iteratedFDeriv_le_sum_coordinateWord n hf x

theorem norm_coordinateJet_le_iteratedFDeriv {f : Space → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (w : Fin n → Fin 3) (x : Space) :
    ‖coordinateJet f (List.ofFn w) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  rw [← iteratedFDeriv_apply_axes_eq_coordinateJet hf]
  simpa only [show ∀ i : Fin n, ‖axis (w i)‖ = 1 by intro i; simp [axis,PiLp.norm_single],
    prod_const_one,mul_one] using
    (iteratedFDeriv ℝ n f x).le_opNorm (fun i => axis (w i))

theorem eLpNorm_iteratedFDeriv_le_coordinateJets {f : Space → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure Space) {C : ℝ≥0∞}
    (hC : ∀ w : Fin n → Fin 3, eLpNorm (coordinateJet f (List.ofFn w)) p μ ≤ C) :
    eLpNorm (iteratedFDeriv ℝ n f) p μ ≤ (3:ℝ≥0∞)^n*C := by
  let D (w : Fin n → Fin 3) (x : Space) := ‖coordinateJet f (List.ofFn w) x‖
  have hDm (w : Fin n → Fin 3) : AEStronglyMeasurable (D w) μ :=
    (continuousOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn).continuousOn).norm.aestronglyMeasurable
  calc
    _ ≤ eLpNorm (∑ w : Fin n → Fin 3, D w) p μ := by
      apply eLpNorm_mono_ae_real
      exact Eventually.of_forall fun x => by simpa only [Finset.sum_apply,D] using
        norm_iteratedFDeriv_le_sum_coordinateJets hf n x
    _ ≤ ∑ w : Fin n → Fin 3, eLpNorm (D w) p μ :=
      eLpNorm_sum_le (fun w _ => hDm w) hp
    _ ≤ ∑ _w : Fin n → Fin 3, C :=
      sum_le_sum fun w _ => (eLpNorm_norm _).trans_le (hC w)
    _ = _ := by simp

theorem lpNorm_iteratedFDeriv_le_coordinateWords {f : Space → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (μ : Measure Space) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ I : List (Fin 3), I.length = n →
      MemLp (coordinateJet f I) 2 μ ∧ lpNorm (coordinateJet f I) 2 μ ≤ C) :
    MemLp (iteratedFDeriv ℝ n f) 2 μ ∧ lpNorm (iteratedFDeriv ℝ n f) 2 μ ≤ (3:ℝ)^n*C := by
  have hWord (w : Fin n → Fin 3) :
      eLpNorm (coordinateJet f (List.ofFn w)) 2 μ ≤ ENNReal.ofReal C := by
    obtain ⟨hMem,hNorm⟩ := h (List.ofFn w) List.length_ofFn
    rw [← ofReal_lpNorm hMem]
    exact ENNReal.ofReal_le_ofReal hNorm
  have hBound := eLpNorm_iteratedFDeriv_le_coordinateJets hf n (by norm_num : (1:ℝ≥0∞) ≤ 2) μ hWord
  have hBound' : eLpNorm (iteratedFDeriv ℝ n f) 2 μ ≤ ENNReal.ofReal ((3:ℝ)^n*C) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3)]
    simpa only [ENNReal.ofReal_ofNat] using hBound
  have hMem : MemLp (iteratedFDeriv ℝ n f) 2 μ :=
    ⟨(hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).aestronglyMeasurable,
      hBound'.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hMem,?_⟩
  rw [← ofReal_lpNorm hMem,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hBound'
  exact hBound'

end ChaplyginBlowup.Sobolev
