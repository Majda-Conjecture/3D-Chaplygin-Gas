import ChaplyginBlowup.PoissonExterior
import ChaplyginBlowup.SpatialCutoff

/- Coordinate product rules adapted from OpenAI, NavierStokesAndEuler,
Euler/MeanScalarProductDerivatives.lean, f9e8bc5b38b6e212696e8a30e3e91517af887bbd,
under Apache-2.0. See ThirdParty/OpenAI-LICENSE.txt. -/
noncomputable section
open Set Metric MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace ChaplyginBlowup.Newtonian
open Helmholtz VectorPotential SpatialCutoff

theorem partialDerivative_add {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivative (f + g) i x = partialDerivative f i x + partialDerivative g i x := by
  unfold partialDerivative
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem partialDerivative_mul {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivative (f * g) i x = g x * partialDerivative f i x + f x * partialDerivative g i x := by
  unfold partialDerivative
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem secondPartial_mul (f g : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space) :
    partialDerivative (partialDerivative (f * g) i) i x =
      g x * partialDerivative (partialDerivative f i) i x +
        2 * partialDerivative f i x * partialDerivative g i x +
        f x * partialDerivative (partialDerivative g i) i x := by
  have heq : partialDerivative (f * g) i =
      g * partialDerivative f i + f * partialDerivative g i := by
    funext y
    exact partialDerivative_mul ((hf.differentiable (by simp)).differentiableAt)
      ((hg.differentiable (by simp)).differentiableAt) i
  have hdf := contDiff_partialDerivative f hf i
  have hdg := contDiff_partialDerivative g hg i
  have h₁ : DifferentiableAt ℝ (g * partialDerivative f i) x :=
    ((hg.mul hdf).differentiable (by simp)).differentiableAt
  have h₂ : DifferentiableAt ℝ (f * partialDerivative g i) x :=
    ((hf.mul hdg).differentiable (by simp)).differentiableAt
  rw [heq, partialDerivative_add h₁ h₂ i,
    partialDerivative_mul (f := g) (g := partialDerivative f i)
      ((hg.differentiable (by simp)).differentiableAt)
      ((hdf.differentiable (by simp)).differentiableAt),
    partialDerivative_mul (f := f) (g := partialDerivative g i)
      ((hf.differentiable (by simp)).differentiableAt)
      ((hdg.differentiable (by simp)).differentiableAt)]
  ring


theorem laplacian_product (f g : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space) : Δ (f*g) x = g x * Δ f x + (∑ i : Fin 3,
      2 * partialDerivative f i x * partialDerivative g i x) + f x * Δ g x := by
  have hfg : ContDiff ℝ ∞ (f*g) := hf.mul hg
  rw [laplacian_eq_coordinate_sum (f*g) hfg x, laplacian_eq_coordinate_sum f hf x,
    laplacian_eq_coordinate_sum g hg x]
  simp_rw [secondPartial_mul f g hf hg]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

def laplacianTest (φ : ScalarTest) : ScalarTest :=
  ∑ i : Fin 3, coordinateTest (coordinateTest φ i) i

theorem laplacianTest_apply (φ : ScalarTest) (x : Space) :
    laplacianTest φ x = Δ (φ : Space → ℝ) x := by
  rw [laplacian_eq_coordinate_sum φ φ.contDiff, laplacianTest, Fin.sum_univ_three,
    Fin.sum_univ_three]
  rfl

def cutoffTest : ScalarTest :=
  ⟨χ₀, cutoff_gevrey.smooth, (isCompact_closedBall (0 : Space) (1/2 : ℝ)).of_isClosed_subset
    (isClosed_tsupport _) (cutoff_support.trans ball_subset_closedBall), fun _ _ => trivial⟩

def localizedPoisson (φ : ScalarTest) : ScalarTest :=
  ⟨(cutoffTest : Space → ℝ) * poisson φ, cutoffTest.contDiff.mul (poisson_smooth φ),
    cutoffTest.hasCompactSupport.mul_right, fun _ _ => trivial⟩

theorem localizedPoisson_support (φ : ScalarTest) :
    tsupport (localizedPoisson φ : Space → ℝ) ⊆ ball (0 : Space) (1/2) :=
  tsupport_mul_subset_left.trans cutoff_support

/-- Applying Δ to the localized inverse leaves an error away from the inner ball. -/
def cutoffError (φ : ScalarTest) : ScalarTest := laplacianTest (localizedPoisson φ) - φ

def cutoffEnvelope (x : Space) : ℝ :=
  |laplacianTest cutoffTest x| * (normalization / (1/8)) +
    ∑ i : Fin 3, (2 * |coordinateTest cutoffTest i x|) * (normalization / (1/8)^2)

theorem cutoffEnvelope_nonneg (x : Space) : 0 ≤ cutoffEnvelope x := by
  unfold cutoffEnvelope
  positivity [normalization_pos]

theorem cutoffEnvelope_memLp : MemLp cutoffEnvelope 2 volume := by
  have ha (φ : ScalarTest) : MemLp (fun x => |φ x|) 2 volume :=
    (φ.continuous.abs).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := abs) abs_zero)
  apply MemLp.add
  · exact (ha (laplacianTest cutoffTest)).mul_const _
  · apply memLp_finsetSum
    intro i _
    exact ((ha (coordinateTest cutoffTest i)).const_mul 2).mul_const _

theorem cutoffError_bound (φ : ScalarTest)
    (hφ : tsupport (φ : Space → ℝ) ⊆ closedBall (0 : Space) (1/8)) (x : Space) :
    |cutoffError φ x| ≤ cutoffEnvelope x * ∫ y, |φ y| := by
  let m := ∫ y, |φ y|
  have hm : 0 ≤ m := integral_nonneg (fun y => abs_nonneg (φ y))
  change |laplacianTest (localizedPoisson φ) x - φ x| ≤ cutoffEnvelope x * m
  rw [laplacianTest_apply]
  by_cases hx : ‖x‖ < 1/4
  · have hn : (localizedPoisson φ : Space → ℝ) =ᶠ[𝓝 x] poisson φ := by
      have hball : x ∈ ball (0 : Space) (1/4) := by simpa using hx
      filter_upwards [isOpen_ball.mem_nhds hball] with y hy
      change χ₀ y * poisson φ y = _
      rw [cutoff_one (le_of_lt (by simpa using hy)), one_mul]
    rw [(laplacian_congr_nhds hn).eq_of_nhds, poisson_laplacian, sub_self, abs_zero]
    exact mul_nonneg (cutoffEnvelope_nonneg x) hm
  have hx' : (1/4 : ℝ) ≤ ‖x‖ := le_of_not_gt hx
  have sep (y : Space) (hy : y ∈ tsupport (φ : Space → ℝ)) : (1/8 : ℝ) ≤ ‖x-y‖ := by
    have hs : ‖y‖ ≤ 1/8 := by simpa using hφ hy
    linarith [norm_sub_norm_le x y]
  have hzx : φ x = 0 := image_eq_zero_of_notMem_tsupport (f := (φ : Space → ℝ)) (by
    intro h
    have : ‖x‖ ≤ 1/8 := by simpa using hφ h
    linarith)
  change |Δ ((cutoffTest : Space → ℝ) * poisson φ) x - φ x| ≤ _
  rw [laplacian_product _ _ cutoffTest.contDiff (poisson_smooth φ), poisson_laplacian,
    hzx, mul_zero, add_zero, sub_zero, ← laplacianTest_apply]
  have h := abs_add_le (poisson φ x * laplacianTest cutoffTest x)
    (∑ i : Fin 3, 2 * partialDerivative cutoffTest i x * partialDerivative (poisson φ) i x)
  apply h.trans
  calc
    _ ≤ |laplacianTest cutoffTest x| * ((normalization / (1/8)) * m) +
        ∑ i : Fin 3, (2 * |coordinateTest cutoffTest i x|) * ((normalization / (1/8)^2) * m) := by
      apply add_le_add
      · rw [abs_mul, mul_comm |poisson φ x|]
        exact mul_le_mul_of_nonneg_left (poisson_off_support φ x (by norm_num) sep) (abs_nonneg _)
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (poisson_partial_off_support φ i x (by norm_num) sep)
          (mul_nonneg (by norm_num) (abs_nonneg _))
    _ = _ := by simp only [cutoffEnvelope, add_mul, Finset.sum_mul, mul_assoc]

end ChaplyginBlowup.Newtonian
