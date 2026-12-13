import ChaplyginBlowup.SeedBoundedHigherTimeProducts
import ChaplyginBlowup.SeedBilinearHigherTimeGrades

/-! Positive time derivatives of the exceptional term in the mean equation.
The normal and the two velocity factors are evaluated on the same slice. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem fastMeanVelocity_positive_time {T R H μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hH : 0 ≤ H) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (n : ℕ) (hn : 0 < n) (t : Icc (0:ℝ) T)
    (m v θw : SpaceTime → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e (k : ℕ) := if k = 0 then 0 else 1
    let B := max H ((2:ℝ)^n*‖innerSL ℝ (E := Space)‖*H^2)
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ θw S →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) m (t,x)) (H*μ^(e k)) R) →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) (H*μ^(1+e k)) R) →
    (∀ k ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) θw (t,x)) (H*μ^(1+e k)) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => ⟪m z,v z⟫_ℝ • θw z) (t,x))
      ((2:ℝ)^n*‖lsmul ℝ ℝ (E := Space)‖*B^2*μ^3) (2*(2*R)) := by
  intro S d e B hm hv hw gm gv gw
  let J := innerSL ℝ (E := Space)
  let L := lsmul ℝ ℝ (E := Space)
  let a (z : SpaceTime) := J (m z) (v z)
  have hB : H ≤ B := le_max_left _ _
  have hcap : (2:ℝ)^n*‖J‖*H^2 ≤ B := le_max_right _ _
  have g (k : ℕ) (hk : k ≤ n) : SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) a (t,x))
      (B*μ^(1+e k)) (2*R) := by
    cases k with
    | zero =>
      have sm {f : SpaceTime → Space} (hf : ContDiffOn ℝ ∞ f S) :
          ContDiff ℝ ∞ (fun x : Space => f (t,x)) := contDiffOn_univ.mp (hf.comp
            (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
      have g₀ : SpatialGevreySup (fun x : Space => m (t,x)) H R := by simpa [d,e,orderedDerivativeWithin] using gm 0 hk
      have v₀ : SpatialGevreySup (fun x : Space => v (t,x)) (H*μ) R := by simpa [d,e,orderedDerivativeWithin] using gv 0 hk
      have b₀ := SpatialGevreySup.bilinear J (sm hm) (sm hv) hH (mul_nonneg hH hμ) hR g₀ v₀
      have one : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      have cap : ‖J‖*H^2 ≤ B := (le_mul_of_one_le_left (by positivity) one).trans (by
        simpa only [mul_assoc] using hcap)
      have rate : ‖J‖*H*(H*μ) ≤ B*μ := by
        calc
          _ = (‖J‖*H^2)*μ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right cap hμ
      simpa [a,d,e,orderedDerivativeWithin] using spatialGevreySup_mono (by positivity) (by positivity) rate le_rfl b₀
    | succ k =>
      have b := bilinear_positive_time_extra_Mach_sup J hT hR hH hμ hμ₁ 0 1 (k+1)
        (Nat.succ_pos _) t m v hm hv (fun i hi => by simpa only [Nat.zero_add] using gm i (hi.trans hk))
        (fun i hi => gv i (hi.trans hk))
      have pow : (2:ℝ)^(k+1) ≤ 2^n := pow_le_pow_right₀ (by norm_num) hk
      have cap : (2:ℝ)^(k+1)*‖J‖*H^2 ≤ B :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pow (norm_nonneg J)) (sq_nonneg H)).trans hcap
      simpa [a,d,e] using spatialGevreySup_mono (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right cap (sq_nonneg μ)) le_rfl b
  exact bilinear_positive_time_extra_Mach L hT (by positivity) (hH.trans hB) hμ hμ₁ 1 1 n hn t a θw
    ((J.contDiff.comp_contDiffOn hm).clm_apply hv) hw g (fun k hk => spatialGevreyL2_mono
      (by positivity) hR (mul_le_mul_of_nonneg_right hB (pow_nonneg hμ _)) (by linarith) (gw k hk))

end ChaplyginBlowup.Seed
