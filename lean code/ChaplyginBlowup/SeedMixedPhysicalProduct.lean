import ChaplyginBlowup.SeedClosedMixedTimeAngularProduct
import ChaplyginBlowup.DerivativeWeightProduct

/-! The mixed products in the raw finite seed forcing. A positive
time derivative gains a Mach factor and the angular radius is kept
fixed, using the reciprocal-binomial sum for squared factorials. -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem mixed_bilinear_Mach_grade {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T R D A B μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (a c b n : ℕ)
    (t : Icc (0:ℝ) T) (θ : ℝ) (u : SpaceTime × ℝ → E) (v : SpaceTime × ℝ → F) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
    let α (i : ℕ) := List.replicate i ((0,1):SpaceTime × ℝ)
    let e (j : ℕ) : ℕ := if j = 0 then 0 else 1
    let w (i : ℕ) := D^i*(i.factorial:ℝ)^2
    ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
    (∀ i ≤ n, ∀ j ≤ b, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j)
      (fun z => orderedDerivativeWithin Ω (α i) u (z,θ)) (t,x)) (A*μ^(a+e j)*w i) R) →
    (∀ i ≤ n, ∀ j ≤ b, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d j)
      (fun z => orderedDerivativeWithin Ω (α i) v (z,θ)) (t,x)) (B*μ^(c+e j)*w i) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d b)
      (fun z => orderedDerivativeWithin Ω (α n) (fun p => P (u p) (v p)) (z,θ)) (t,x))
      (3*((2:ℝ)^b*‖P‖*A*B)*μ^(a+c+e b)*w n) (2*R) := by
  intro S Ω d α e w hUs hVs gu gv
  have hw (i) : 0 ≤ w i := by dsimp only [w]; positivity
  let coeff := ‖P‖*A*B*μ^(a+c+e b)
  have hcoef : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have est := closed_mixed_time_angular_bilinear P hT hR b n t θ u v
    (fun i j => A*μ^(a+e j)*w i) (fun i j => B*μ^(c+e j)*w i) hUs hVs
    (fun i hi j hj => ⟨mul_nonneg (mul_nonneg hA (pow_nonneg hμ _)) (hw i),gu i hi j hj⟩)
    (fun i hi j hj => ⟨mul_nonneg (mul_nonneg hB (pow_nonneg hμ _)) (hw i),gv i hi j hj⟩)
  have angular (i : ℕ) (hi : i ≤ n) :
      (n.choose i:ℝ)*w i*w (n-i) ≤ (n.choose i:ℝ)⁻¹*w n := by
    simpa only [w,DerivativeWeight.weight,zero_mul,Real.exp_zero,mul_one]
      using DerivativeWeight.choose_mul_weights_le hi (A := 0) (by norm_num) hD hD le_rfl le_rfl
  have byTime (j : ℕ) (hj : j ≤ b) :
      μ^(a+e j)*μ^(c+e (b-j)) ≤ μ^(a+c+e b) := by
    rw [← pow_add]
    apply pow_le_pow_of_le_one hμ hu
    dsimp only [e]
    split <;> split <;> split <;> omega
  have count : (∑ j ∈ range (b+1), (b.choose j:ℝ)) = (2:ℝ)^b := by exact_mod_cast b.sum_range_choose
  have cost (i : ℕ) (hi : i ∈ range (n+1)) :
      (n.choose i:ℝ)*(∑ j ∈ range (b+1), (b.choose j:ℝ)*(‖P‖*(A*μ^(a+e j)*w i)*(B*μ^(c+e (b-j))*w (n-i)))) ≤
        (n.choose i:ℝ)⁻¹*((2:ℝ)^b*coeff*w n) := by
    have wi := angular i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    calc
      _ ≤ (n.choose i:ℝ)*(∑ j ∈ range (b+1), (b.choose j:ℝ)*(coeff*w i*w (n-i))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc
          _ = (‖P‖*A*B*w i*w (n-i))*(μ^(a+e j)*μ^(c+e (b-j))) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left (byTime j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
            (mul_nonneg (mul_nonneg (by positivity) (hw i)) (hw (n-i)))).trans_eq (by dsimp only [coeff]; ring)
      _ = ((2:ℝ)^b*coeff)*((n.choose i:ℝ)*w i*w (n-i)) := by rw [← sum_mul,count]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left wi (mul_nonneg (by positivity) hcoef)).trans_eq (by ring)
  have pos (i j : ℕ) : 0 ≤ ‖P‖*(A*μ^(a+e j)*w i)*(B*μ^(c+e (b-j))*w (n-i)) :=
    mul_nonneg (mul_nonneg (norm_nonneg P) (mul_nonneg (mul_nonneg hA (pow_nonneg hμ _)) (hw i)))
      (mul_nonneg (mul_nonneg hB (pow_nonneg hμ _)) (hw (n-i)))
  refine spatialGevreyL2_mono (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (pos i j))) (by positivity) ?_ le_rfl est
  calc
    _ ≤ ∑ i ∈ range (n+1), (n.choose i:ℝ)⁻¹*((2:ℝ)^b*coeff*w n) := sum_le_sum cost
    _ = (∑ i ∈ range (n+1), (n.choose i:ℝ)⁻¹)*((2:ℝ)^b*coeff*w n) := (sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right (DerivativeWeight.sum_inv_choose_le_three n)
      (mul_nonneg (mul_nonneg (by positivity) hcoef) (hw n))).trans_eq (by dsimp only [coeff]; ring)

end ChaplyginBlowup.Seed
