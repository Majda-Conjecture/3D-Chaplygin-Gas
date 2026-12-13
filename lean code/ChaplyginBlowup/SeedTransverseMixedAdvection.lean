import ChaplyginBlowup.SeedTransverseMixedSoundGradient
import ChaplyginBlowup.SeedMixedPhysicalProduct

/-! The slow quadratic velocity term of the second transverse force.
Spatial differentiation acts on the physical leading velocity before
the two factors are multiplied. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem uniform_angular_time_product {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T R D A B : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (i j : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ)
    (u : SpaceTime × ℝ → E) (v : SpaceTime × ℝ → F) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α (k : ℕ) := List.replicate k ((0,1):SpaceTime × ℝ)
    let W (k : ℕ) := D^k*(k.factorial:ℝ)^2
    ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
    (∀ n ≤ j, ∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k)
      (fun z => orderedDerivativeWithin Ω (α n) u (z,θ)) (t,x)) (A*W n) R) →
    (∀ n ≤ j, ∀ k ≤ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k)
      (fun z => orderedDerivativeWithin Ω (α n) v (z,θ)) (t,x)) (B*W n) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z => orderedDerivativeWithin Ω (α j)
      (fun e => P (u e) (v e)) (z,θ)) (t,x)) (3*((2:ℝ)^i*‖P‖*A*B)*W j) (2*R) := by
  intro S Ω d α W su sv gu gv
  have bound := mixed_bilinear_Mach_grade P hT hR hD hA hB (μ := 1) zero_le_one le_rfl 0 0 i j t θ u v su sv
    (fun n hn k hk => by simpa only [one_pow,mul_one] using gu n hn k hk)
    (fun n hn k hk => by simpa only [one_pow,mul_one] using gv n hn k hk)
  simpa only [one_pow,mul_one] using bound

theorem transverse_advection_mixed_grade {T R D A B μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ)
    (i j : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ) (u v : SpaceTime × ℝ → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α (k : ℕ) := List.replicate k ((0,1):SpaceTime × ℝ)
    let W (k : ℕ) := D^k*(k.factorial:ℝ)^2
    let J (e : SpaceTime × ℝ) := fderiv ℝ (fun x => v ((e.1.1,x),e.2)) e.1.2
    let P := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
    ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
    (∀ n ≤ j, ∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k)
      (fun z => orderedDerivativeWithin Ω (α n) v (z,θ)) (t,x)) ((A*μ)*W n) R ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k)
      (fun z => orderedDerivativeWithin Ω (α n) u (z,θ)) (t,x)) ((B*μ)*W n) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z => orderedDerivativeWithin Ω (α j)
      (fun e => J e (u e)) (z,θ)) (t,x)) ((3*((2:ℝ)^i*‖P‖*(12*R*A)*B)*W j)*μ^2) (2*(4*R)) := by
  intro S Ω d α W J P su sv raw
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have sJ : ContDiffOn ℝ ∞ J Ω :=
    ((sv.fderivWithin ho (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := inc))).congr
      (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (sv.differentiableOn (by simp)))
  have jac (n : ℕ) (hn : n ≤ j) (k : ℕ) (hk : k ≤ i) :
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k)
        (fun z => orderedDerivativeWithin Ω (α n) J (z,θ)) (t,x)) ((12*R*(A*μ))*W n) (4*R) := by
    let v' (z : SpaceTime) := orderedDerivativeWithin Ω (α n) v (z,θ)
    have sv' : ContDiffOn ℝ ∞ v' S := (orderedDerivativeWithin_contDiffOn ho sv (α n)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
    have eq : EqOn (fun z => orderedDerivativeWithin Ω (α n) J (z,θ))
        (fun z => fderiv ℝ (fun x => v' (z.1,x)) z.2) S :=
      fun z hz => profile_spatial_derivative_word hT (α n) sv (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
    have time := funext fun x : Space => orderedDerivativeWithin_congr_eqOn eq (d k)
      (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    have w₀ : 0 ≤ W n := mul_nonneg (pow_nonneg hD _) (sq_nonneg _)
    have bound := spatialJacobian_time_sup_grade hT (mul_nonneg (mul_nonneg hA hμ) w₀) hR k t v' sv' (raw n hn k hk).1
    rw [time,mul_assoc (12*R) (A*μ) (W n)]
    exact bound
  have bound := uniform_angular_time_product P hT (by positivity : 0 ≤ 4*R) hD (by positivity : 0 ≤ 12*R*(A*μ))
    (mul_nonneg hB hμ) i j t θ J u sJ su jac (fun n hn k hk => spatialGevreyL2_mono
      (mul_nonneg (mul_nonneg hB hμ) (mul_nonneg (pow_nonneg hD _) (sq_nonneg _))) hR le_rfl
      (show R ≤ 4*R by linarith) (raw n hn k hk).2)
  have cost : 3*((2:ℝ)^i*‖P‖*(12*R*(A*μ))*(B*μ))*W j =
      (3*((2:ℝ)^i*‖P‖*(12*R*A)*B)*W j)*μ^2 := by ring
  exact cost ▸ bound

end ChaplyginBlowup.Seed
