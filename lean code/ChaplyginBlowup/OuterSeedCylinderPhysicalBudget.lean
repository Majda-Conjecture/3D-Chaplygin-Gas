import ChaplyginBlowup.OuterSeedPhysicalPhaseWord
import ChaplyginBlowup.OuterSeedCompactGevreyGraphs

/-! A single exponent, chosen before the Mach number, pays every word on
the physical graph of a periodic profile from its weighted cylinder jets. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev DerivativeWeight

/-- Separate polynomial cost on the original space-angle cylinder at each of
the finite number of scaled time levels. -/
def seedCylinderDerivativeBounds (T freq X : ℝ) (k q : ℕ)
    (φ : SpaceTime → ℝ) (A : SoundProfile) : Prop :=
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) Angle.period))
  ∀ (i : Fin (q+1)) (t : I) (n : ℕ),
    let P := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i.val]) A
    eLpNorm (iteratedFDeriv ℝ n (fun y : Space × ℝ => P ((t,y.1),y.2))) 2 ν ≤
      ENNReal.ofReal (X^k*weight n 0 (X^k))

set_option maxHeartbeats 7000000 in
theorem physical_word_budget_of_cylinder (k : ℕ) (D G : ℝ) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (L : SoundState →L[ℝ] AcousticFibre) :
    ∃ p : ℕ, ∀ {T X freq : ℝ}, (ht : 0 < T) → (hx : 2 ≤ X) → (hf : 1 ≤ freq) →
    ∀ q {K : Set Space}, IsClosed K → ∀ (φ : SpaceTime → ℝ) (A : SoundProfile),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ A Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => A (z,θ)) Angle.period) →
    (∀ t ∈ I, ∀ x ∉ K, ∀ θ, A ((t,x),θ) = 0) →
    (∀ t : I, ∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n 0 G) →
    seedCylinderDerivativeBounds T freq X k q φ A →
    seedPhysicalWordBounds T freq X p q (L ∘ A ∘ phaseGraph freq φ) := by
  let S₀ := Real.sqrt (2/Angle.period+2*Angle.period)
  let C (x : ℝ) := ‖L‖*(S₀*(x^k*x^k))
  let R (x : ℝ) := G*(D*(4*x^k)+2)
  have poly := HasSeedScalePowerBound.coordinate.pow k
  have cost : HasSeedScalePowerBound C := (HasSeedScalePowerBound.const ‖L‖).mul
    ((HasSeedScalePowerBound.const S₀).mul (poly.mul poly))
  have radius : HasSeedScalePowerBound R := (HasSeedScalePowerBound.const G).mul
    (((HasSeedScalePowerBound.const D).mul ((HasSeedScalePowerBound.const 4).mul poly)).add
      (HasSeedScalePowerBound.const 2))
  obtain ⟨p,gate⟩ := cost.max radius
  refine ⟨p,?_⟩
  intro T X freq ht hx hf q K hk φ A I S Ω sφ sA per off phase budget
  intro i l t
  have hX := one_le_two.trans hx
  have xp := pow_nonneg (zero_le_one.trans hX) k
  have r0 : 0 ≤ R X := mul_nonneg hg (add_nonneg (mul_nonneg hd (mul_nonneg (by norm_num) xp)) (by norm_num))
  have both := (le_abs_self _).trans (gate X hx)
  have hc : C X ≤ X^p := (le_max_left _ _).trans both
  have hr : R X ≤ X^p := (le_max_right _ _).trans both
  have read := physical_phase_word_of_cylinder ht Angle.period_pos hf xp (one_le_pow₀ hX)
    hg hd hk i.val l φ A L sφ sA per off t (phase t) (budget i t)
  apply read.trans (ENNReal.ofReal_le_ofReal _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hf) _)
  change C X*weight l.length 0 (R X) ≤ _
  simp only [DerivativeWeight.weight,zero_mul,Real.exp_zero,mul_one]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc (pow_le_pow_left₀ r0 hr l.length)
    (pow_nonneg r0 _) (pow_nonneg (zero_le_one.trans hX) _)) (sq_nonneg _)

end ChaplyginBlowup.Seed
