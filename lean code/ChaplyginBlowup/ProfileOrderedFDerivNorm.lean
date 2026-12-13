import ChaplyginBlowup.TransverseLabelAngleDerivativeNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Transfer the finite coordinate comparison to the measured jet
classes. The two radius factors are independent of the profile. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedFDerivWithin_le_labelAngle_jet {O : Set (Space × ℝ)} (hO : IsOpen O)
    {x : Space × ℝ} (hx : x ∈ O) (u : Space × ℝ → E) (hu : ContDiffOn ℝ ∞ u O) (m : ℕ) :
    ‖iteratedFDerivWithin ℝ m u O x‖ ≤ 4^m*‖orderedWordJet transverseLabelAngleAxis u x m‖ := by
  let C := ‖orderedWordJet transverseLabelAngleAxis u x m‖/(m.factorial:ℝ)^2
  have hm : (m.factorial:ℝ)^2 ≠ 0 := by positivity
  have hFac : C*(m.factorial:ℝ)^2 = ‖orderedWordJet transverseLabelAngleAxis u x m‖ := div_mul_cancel₀ _ hm
  have h₀ : C*weight m 0 1 = ‖orderedWordJet transverseLabelAngleAxis u x m‖ := by
    simpa [weight] using hFac
  have h := norm_iteratedFDerivWithin_transverseLabelAngle_le_weight hO hx u hu m h₀.ge
  refine h.trans_eq ?_
  calc
    _ = 4^m*(C*(m.factorial:ℝ)^2) := by simp [weight]; ring
    _ = _ := by rw [hFac]

theorem norm_labelAngle_jet_le_iteratedFDeriv {u : Space × ℝ → E} (hu : ContDiff ℝ ∞ u)
    (x : Space × ℝ) (m : ℕ) :
    ‖orderedWordJet transverseLabelAngleAxis u x m‖ ≤ 2^m*‖iteratedFDeriv ℝ m u x‖ := by
  let C := ‖iteratedFDeriv ℝ m u x‖/(m.factorial:ℝ)^2
  have hm : (m.factorial:ℝ)^2 ≠ 0 := by positivity
  have hFac : C*(m.factorial:ℝ)^2 = ‖iteratedFDeriv ℝ m u x‖ := div_mul_cancel₀ _ hm
  have h₀ : C*weight m 0 1 = ‖iteratedFDeriv ℝ m u x‖ := by simpa [weight] using hFac
  have h := norm_transverseLabelAngle_orderedWordJet_le_weight isOpen_univ (mem_univ x) u hu.contDiffOn m
    (by rw [iteratedFDerivWithin_univ,h₀])
  refine h.trans_eq ?_
  calc
    _ = 2^m*(C*(m.factorial:ℝ)^2) := by simp [weight]; ring
    _ = _ := by rw [hFac]

theorem memLp_and_lpNorm_le_of_pointwise_norm_le_mul {V F G : Type*} [MeasurableSpace V]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure V} {p : ℝ≥0∞}
    {u : V → F} {v : V → G} (hu : AEStronglyMeasurable u μ) (hv : MemLp v p μ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖u x‖ ≤ C*‖v x‖) :
    MemLp u p μ ∧ lpNorm u p μ ≤ C*lpNorm v p μ := by
  let g : V → ℝ := C • (fun x => ‖v x‖)
  have hg : MemLp g p μ := hv.norm.const_smul C
  have hLe (x : V) : ‖u x‖ ≤ g x := h x
  refine ⟨hg.mono' hu (Eventually.of_forall hLe),(lpNorm_mono_real hg hLe).trans_eq ?_⟩
  rw [show g = C • (fun x => ‖v x‖) by rfl,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hC,
    lpNorm_norm hv.aestronglyMeasurable]

theorem memLp_and_lpNorm_labelAngle_jet_le_weight {u : Space × ℝ → E} (hu : ContDiff ℝ ∞ u)
    {μ : Measure (Space × ℝ)} {p : ℝ≥0∞} {A R C : ℝ} (m : ℕ)
    (h : MemLp (iteratedFDeriv ℝ m u) p μ ∧ lpNorm (iteratedFDeriv ℝ m u) p μ ≤ C*weight m A R) :
    let j (x : Space × ℝ) := orderedWordJet transverseLabelAngleAxis u x m
    MemLp j p μ ∧ lpNorm j p μ ≤ C*weight m A (2*R) := by
  intro j
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → Fin 4 => E)).symm
  have hCont : Continuous j := L.continuous.comp (continuous_pi fun w => continuousOn_univ.mp
    ((orderedDerivative_contDiffOn isOpen_univ (List.ofFn (transverseLabelAngleAxis ∘ w)) hu.contDiffOn).continuousOn))
  have hj := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hCont.aestronglyMeasurable h.1
    (show 0 ≤ (2:ℝ)^m by positivity) (fun x => norm_labelAngle_jet_le_iteratedFDeriv hu x m)
  refine ⟨hj.1,(hj.2.trans (mul_le_mul_of_nonneg_left h.2 (by positivity))).trans_eq ?_⟩
  simp only [weight,mul_pow]
  ring

end ChaplyginBlowup.Ray
