import ChaplyginBlowup.SeedUniformClosedTimeSup
import ChaplyginBlowup.SeedReciprocalSoundSlabRate

/-! Positive closed-time orders of a nonvanishing scalar reciprocal.
The only differentiated coefficient is the original denominator. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem reciprocal_next_time_grade {T R A B ε : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε) (n : ℕ) (t : Icc (0:ℝ) T) (c : SpaceTime → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
    let b := fun z => (c z)⁻¹
    let P := lsmul ℝ ℝ (E := ℝ)
    ContDiffOn ℝ ∞ c S → (∀ z ∈ S, c z ≠ 0) →
    (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) b (t,x)) A R) →
    (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d (j+1)) c (t,x)) (B*ε) R) →
    SpatialGevreySup (fun x => orderedDerivativeWithin S (d (n+1)) b (t,x))
      (((2:ℝ)^n*‖-P‖*((2:ℝ)^n*(‖P‖*A*A))*B)*ε) (2*(2*R)) := by
  intro S d b P hc hn gi gc
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hb : ContDiffOn ℝ ∞ b S := hc.inv hn
  let D (z : SpaceTime) := fderivWithin ℝ c S z (1,0)
  have hD : ContDiffOn ℝ ∞ D S := (hc.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const
  have law : EqOn (fun z => fderivWithin ℝ b S z (1,0)) (fun z => (-P) ((b z)*(b z)) (D z)) S := by
    intro z hz
    have h := (hasDerivAt_inv (hn z hz)).comp_hasFDerivWithinAt z ((hc.differentiableOn (by simp) z hz).hasFDerivWithinAt)
    change fderivWithin ℝ b S z (1,0) = (-P) (b z*b z) (D z)
    rw [show fderivWithin ℝ b S z = _ from h.fderivWithin (hS z hz)]
    change -(c z^2)⁻¹*D z = -((c z)⁻¹*(c z)⁻¹*D z)
    rw [← inv_pow,pow_two,neg_mul]
  let K := (2:ℝ)^n*(‖P‖*A*A)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have gb (j) (hj : j ≤ n) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d j) (fun z => b z*b z) (t,x)) K (2*R) := by
    have g := bilinear_time_uniform_sup P hT hR hA hA j t b b hb hb (fun k hk => gi k (hk.trans hj))
      (fun k hk => gi k (hk.trans hj))
    exact spatialGevreySup_mono (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) (by positivity)) le_rfl g
  have gd (j) (hj : j ≤ n) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d j) D (t,x)) (B*ε) (2*R) := by
    have rd (x : Space) : orderedDerivativeWithin S (d j) D (t,x) = orderedDerivativeWithin S (d (j+1)) c (t,x) :=
      orderedDerivativeWithin_slab_directional hT (d j) (1,0) hc (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    simp_rw [rd]
    exact spatialGevreySup_mono (mul_nonneg hB hε) hR le_rfl (by linarith) (gc j hj)
  have g := bilinear_time_uniform_sup (-P) hT (by positivity : 0 ≤ 2*R) hK (mul_nonneg hB hε)
    n t (fun z => b z*b z) D (hb.mul hb) hD gb gd
  have eq (x : Space) : orderedDerivativeWithin S (d (n+1)) b (t,x) =
      orderedDerivativeWithin S (d n) (fun z => (-P) (b z*b z) (D z)) (t,x) :=
    (orderedDerivativeWithin_slab_directional hT (d n) (1,0) hb (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)).symm.trans
      (orderedDerivativeWithin_congr_eqOn law (d n) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩))
  simp_rw [eq]
  convert g using 1
  dsimp only [K]
  ring

end ChaplyginBlowup.Seed
