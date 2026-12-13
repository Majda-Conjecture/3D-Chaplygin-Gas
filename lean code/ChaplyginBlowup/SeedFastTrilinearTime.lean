import ChaplyginBlowup.SeedBoundedHigherTimeProducts
import ChaplyginBlowup.SeedUniformTimeProduct

/-! Uniformly estimate the other three products in the fast source. In
each product one of the two profile factors is already a sound component. -/
noncomputable section
open Set Finset
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem trilinear_time_uniform_grade {E F G V W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : E →L[ℝ] F →L[ℝ] G) (L : G →L[ℝ] V →L[ℝ] W)
    {T R A B C : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (n : ℕ) (t : Icc (0:ℝ) T) (a : SpaceTime → E) (b : SpaceTime → F) (c : SpaceTime → V) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ c S →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) a (t,x)) A R) →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) b (t,x)) B R) →
    (∀ k ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) c (t,x)) C R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => L (J (a z) (b z)) (c z)) (t,x))
      ((2:ℝ)^n*(‖L‖*((2:ℝ)^n*(‖J‖*A*B))*C)) (2*(2*R)) := by
  intro S d ha hb hc ga gb gc
  apply bilinear_time_uniform_grade L hT (by positivity) (by positivity) hC n t
    (fun z => J (a z) (b z)) c ((J.contDiff.comp_contDiffOn ha).clm_apply hb) hc
  · intro k hk
    have g := bilinear_higher_closed_time_gevreySup J hT k t a b (fun _ => A) (fun _ => B) hR ha hb
      (fun i hi => ⟨hA,ga i (hi.trans hk)⟩) (fun i hi => ⟨hB,gb i (hi.trans hk)⟩)
    have sum : (∑ i ∈ range (k+1), (k.choose i:ℝ)) = (2:ℝ)^k := by exact_mod_cast k.sum_range_choose
    rw [← sum_mul,sum] at g
    exact spatialGevreySup_mono (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (by positivity)) le_rfl g
  · intro k hk
    exact spatialGevreyL2_mono hC hR le_rfl (by linarith) (gc k hk)

end ChaplyginBlowup.Seed
