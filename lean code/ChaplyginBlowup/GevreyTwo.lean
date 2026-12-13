import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Products and composition with scalar-valued affine maps preserve Gevrey bounds of order 2. -/
noncomputable section
open scoped ContDiff

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure GevreyTwo (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  estimates : ∃ A R : ℝ, 0 ≤ A ∧ 0 ≤ R ∧ ∀ (n : ℕ) (x : E),
    ‖iteratedFDeriv ℝ n f x‖ ≤ A * R^n * (n.factorial : ℝ)^2

theorem GevreyTwo.uniform {f : E → ℝ} (hf : GevreyTwo f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ n f x‖ ≤ C^(n+1) * (n.factorial : ℝ)^2 := by
  obtain ⟨A,R,hA,hR,h⟩ := hf.estimates
  let C := max A (max R 1)
  have hAC : A ≤ C := le_max_left .. 
  have hRC : R ≤ C := (le_max_left ..).trans (le_max_right ..)
  refine ⟨C, (le_max_right ..).trans (le_max_right ..), ?_⟩
  intro n x
  rw [pow_succ']
  exact (h n x).trans (by gcongr)

theorem GevreyTwo.mul {f g : E → ℝ} (hf : GevreyTwo f) (hg : GevreyTwo g) :
    GevreyTwo (fun y => f y * g y) := by
  obtain ⟨A,R,hA,hR,hf'⟩ := hf.estimates
  obtain ⟨B,S,hB,hS,hg'⟩ := hg.estimates
  refine ⟨hf.smooth.mul hg.smooth, A*B, R+S, mul_nonneg hA hB, add_nonneg hR hS, ?_⟩
  intro n x
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n-i) g x‖ ≤
        (R^i * S^(n-i) * (n.choose i : ℝ)) * (A * B * (n.factorial : ℝ)^2) := by
    have hsum : i + (n-i) = n := by have := Finset.mem_range.mp hi; omega
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add i (n-i)
    rw [hsum] at hd
    have hfac : (i.factorial : ℝ) * ((n-i).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) hd
    calc
      _ ≤ n.choose i * (A * R^i * (i.factorial : ℝ)^2) *
          (B * S^(n-i) * ((n-i).factorial : ℝ)^2) := by
        gcongr
        · exact hf' _ _
        · exact hg' _ _
      _ = (R^i * S^(n-i) * (n.choose i : ℝ)) *
          (A * B * ((i.factorial : ℝ) * ((n-i).factorial : ℝ))^2) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ _ := norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (mod_cast le_top)
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.sum_mul, ← add_pow]; ring

/-- A one-dimensional Gevrey function may be composed with a spatial linear functional followed by a translation. -/
theorem GevreyTwo.affine {f : ℝ → ℝ} (hf : GevreyTwo f) (L : E →L[ℝ] ℝ) (b : ℝ) :
    GevreyTwo (fun x => f (L x + b)) := by
  obtain ⟨A,R,hA,hR,h⟩ := hf.estimates
  have hs : ContDiff ℝ ∞ (fun t : ℝ => f (t+b)) :=
    hf.smooth.comp (contDiff_id.add contDiff_const)
  refine ⟨hs.comp L.contDiff, A, R * ‖L‖, hA, mul_nonneg hR (norm_nonneg _), ?_⟩
  intro n x
  change ‖iteratedFDeriv ℝ n ((fun t : ℝ => f (t+b)) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hs x (mod_cast le_top)]
  have hc := (iteratedFDeriv ℝ n (fun t : ℝ => f (t+b)) (L x)).norm_compContinuousLinearMap_le
    (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_add_const] at hc
  have hh := h n (L x + b)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
  calc
    _ ≤ _ := hc
    _ ≤ (A * R^n * (n.factorial : ℝ)^2) * ‖L‖^n :=
      mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [mul_pow]; ring

end ChaplyginBlowup
