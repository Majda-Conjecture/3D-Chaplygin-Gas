import ChaplyginBlowup.SeedBoundedHigherTimeProducts

/-! Multiplication of background coefficients whose zeroth time order
is bounded and whose positive time orders all gain one Mach power. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem coefficient_product_time_grades {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T H R μ : ℝ} (hT : 0 < T) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (n : ℕ) (t : Icc (0:ℝ) T)
    (f : SpaceTime → E) (g : SpaceTime → F) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
    let e (j : ℕ) : ℕ := if j = 0 then 0 else 1
    ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S →
    (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) f (t,x)) (H*μ^(e j)) R) →
    (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) g (t,x)) (H*μ^(e j)) R) →
    ∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) (fun z => P (f z) (g z)) (t,x))
      (((2:ℝ)^n*‖P‖*H^2)*μ^(e j)) (2*R) := by
  intro S d e hf hg gf gg j hj
  have hj₂ : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
  have size : 2^j*‖P‖*H^2 ≤ 2^n*‖P‖*H^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj₂ (norm_nonneg P)) (sq_nonneg H)
  by_cases hz : j = 0
  · subst j
    have sl {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : SpaceTime → Y}
        (sm : ContDiffOn ℝ ∞ u S) : ContDiff ℝ ∞ (fun x : Space => u (t,x)) := contDiffOn_univ.mp
      (sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
    have f₀ : SpatialGevreySup (fun x => f (t,x)) H R := by
      simpa [d,e,orderedDerivativeWithin] using gf 0 (Nat.zero_le _)
    have g₀ : SpatialGevreySup (fun x => g (t,x)) H R := by
      simpa [d,e,orderedDerivativeWithin] using gg 0 (Nat.zero_le _)
    have q := SpatialGevreySup.bilinear P (sl hf) (sl hg) hH hH hR f₀ g₀
    have cmp : ‖P‖*H*H ≤ 2^n*‖P‖*H^2 := by simpa only [pow_zero,one_mul,pow_two,← mul_assoc] using size
    simpa only [d,e,List.replicate_zero,orderedDerivativeWithin,if_pos rfl,pow_zero,mul_one] using
      spatialGevreySup_mono (mul_nonneg (mul_nonneg (norm_nonneg P) hH) hH) (by positivity) cmp le_rfl q
  · have q := bilinear_positive_time_extra_Mach_sup P hT hR hH hμ hu 0 0 j (Nat.pos_of_ne_zero hz) t f g hf hg
      (fun i hi => by simpa only [Nat.zero_add] using gf i (hi.trans hj))
      (fun i hi => by simpa only [Nat.zero_add] using gg i (hi.trans hj))
    simp only [Nat.zero_add,pow_one] at q
    simpa only [e,if_neg hz,pow_one] using spatialGevreySup_mono
      (show 0 ≤ 2^j*‖P‖*H^2*μ by positivity) (by positivity) (mul_le_mul_of_nonneg_right size hμ) le_rfl q

end ChaplyginBlowup.Seed
