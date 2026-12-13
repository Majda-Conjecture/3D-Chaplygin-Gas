import ChaplyginBlowup.SeedGevreySpatialShift
import ChaplyginBlowup.SeedGevreyBilinearSpatial
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! Close the differentiated symmetric equation under its finite sums and
bilinear products of actual spatial derivatives. -/

noncomputable section

open Set MeasureTheory Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SpatialGevreySup.add_const {f : Space → E} (hf : ContDiff ℝ ∞ f)
    {A R : ℝ} (hR : 0 ≤ R) (h : SpatialGevreySup f A R) (a : E) :
    SpatialGevreySup (fun x => a+f x) (‖a‖+A) R := by
  intro l x
  rw [orderedDerivative_add isOpen_univ _ (contDiffOn_const (c := a)) hf.contDiffOn (mem_univ x)]
  cases l with
  | nil =>
    simpa only [List.length_nil,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,
      List.map_nil,orderedDerivative] using (norm_add_le a (f x)).trans
      (add_le_add (le_refl ‖a‖) (by simpa only [List.length_nil,pow_zero,Nat.factorial_zero,Nat.cast_one,
        one_pow,mul_one,List.map_nil,orderedDerivative] using h [] x))
  | cons i l =>
    rw [Acoustic.orderedDerivative_const_nonempty a _ (by simp)]
    simp only [Pi.zero_apply,zero_add]
    exact (h (i::l) x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg a)) (pow_nonneg hR _)) (sq_nonneg _))

theorem SpatialGevreyL2.add {f g : Space → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B R : ℝ} (hF : SpatialGevreyL2 f A R) (hG : SpatialGevreyL2 g B R) :
    SpatialGevreyL2 (fun x => f x+g x) (A+B) R := by
  intro l D
  have he : D = orderedDerivative (l.map axis) f + orderedDerivative (l.map axis) g :=
    funext fun x => orderedDerivative_add isOpen_univ _ hf.contDiffOn hg.contDiffOn (mem_univ x)
  rw [he]
  exact ⟨(hF l).1.add (hG l).1, (lpNorm_add_le (hF l).1 (by norm_num)).trans
    ((add_le_add (hF l).2 (hG l).2).trans_eq (by ring))⟩

theorem SpatialGevreyL2.nsmul {f : Space → E} (hf : ContDiff ℝ ∞ f)
    {A R : ℝ} (hF : SpatialGevreyL2 f A R) (n : ℕ) :
    SpatialGevreyL2 (fun x => n • f x) ((n:ℝ)*A) R := by
  intro l D
  let M := (n:ℝ) • ContinuousLinearMap.id ℝ E
  have hm (a : E) : M a = n • a := by
    simp only [M,smul_apply,id_apply,Nat.cast_smul_eq_nsmul]
  have he : D = n • orderedDerivative (l.map axis) f := by
    funext x
    change orderedDerivative (l.map axis) (fun y => n • f y) x = n • orderedDerivative (l.map axis) f x
    simp only [← hm]
    exact orderedDerivative_map isOpen_univ _ M hf.contDiffOn (mem_univ x)
  rw [he]
  refine ⟨by simpa only [Nat.cast_smul_eq_nsmul] using (hF l).1.const_smul (n:ℝ),?_⟩
  rw [lpNorm_nsmul,nsmul_eq_mul]
  calc
    _ ≤ (n:ℝ)*(A*R^l.length*(l.length.factorial:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hF l).2 (Nat.cast_nonneg n)
    _ = _ := by ring

theorem SpatialGevreyL2.finset_sum {ι : Type*} (s : Finset ι) {f : ι → Space → E}
    {A : ι → ℝ} {R : ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (hF : ∀ i ∈ s, SpatialGevreyL2 (f i) (A i) R) :
    SpatialGevreyL2 (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, A i) R := by
  intro l D
  have he : D = ∑ i ∈ s, orderedDerivative (l.map axis) (f i) := by
    funext x
    simpa only [Finset.sum_apply] using orderedDerivative_finset_sum isOpen_univ (l.map axis)
      s f (fun i hi => (hf i hi).contDiffOn) (mem_univ x)
  rw [he]
  refine ⟨memLp_finsetSum' s (fun i hi => (hF i hi l).1),?_⟩
  exact (lpNorm_sum_le (fun i hi => (hF i hi l).1) (by norm_num)).trans
    ((sum_le_sum fun i hi => (hF i hi l).2).trans_eq (by simp only [sum_mul]))

theorem SpatialGevreyL2.bilinear {K F : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : K →L[ℝ] E →L[ℝ] F) {g : Space → K} (hg : ContDiff ℝ ∞ g)
    {f : Space → E} (hf : ContDiff ℝ ∞ f) {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hG : SpatialGevreySup g A R) (hF : SpatialGevreyL2 f B R) :
    SpatialGevreyL2 (fun x => P (g x) (f x)) (‖P‖*A*B) (2*R) :=
  orderedDerivative_gevreyBilinear_bound P hg hf hA hB hR hG hF

end ChaplyginBlowup.Seed
