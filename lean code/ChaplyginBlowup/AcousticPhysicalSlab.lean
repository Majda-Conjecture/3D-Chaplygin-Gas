import ChaplyginBlowup.AcousticLowerPath
import ChaplyginBlowup.AcousticPrincipalDerivative
import ChaplyginBlowup.AcousticPrincipalPath
import ChaplyginBlowup.SymmetricSlabCoefficients

/-! The Cauchy problem uses the canonical coefficients of the physical
background, with the same scalar drift off shell as on shell. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

private theorem diagonalSum_abs_le (A : Space →L[ℝ] Space) :
    |∑ i : Fin 3, A (axis i) i| ≤ 3 * ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
      exact (PiLp.norm_apply_le (A (axis i)) i).trans
        (by simpa only [hn,mul_one] using A.le_opNorm (axis i))
    _ = _ := by simp

theorem acousticPhysicalLowerMemLp {c : Space → ℝ} {v : Space → Space}
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v) {Kc Kv : ℝ≥0}
    (hKc : ∀ x, ‖fderiv ℝ c x‖ ≤ Kc) (hKv : ∀ x, ‖fderiv ℝ v x‖ ≤ Kv) :
    MemLp (fun x => acousticLower (divergence v x) (gradient c x) (fderiv ℝ v x))
      ∞ (volume : Measure Space) := by
  have hA := hv.continuous_fderiv one_ne_zero
  have hd : Continuous (divergence v) :=
    continuous_finsetSum _ fun i _ =>
      (EuclideanSpace.proj i).continuous.comp (hA.clm_apply continuous_const)
  have hk : Continuous (gradient c) :=
    (toDual ℝ Space).symm.continuous.comp (hc.continuous_fderiv one_ne_zero)
  apply acousticLower_coefficient_memLp hd hk hA (D := 3*(Kv:ℝ)) (G := (Kc:ℝ)) ?_ ?_ hKv
  · intro x
    exact (diagonalSum_abs_le (fderiv ℝ v x)).trans
      (mul_le_mul_of_nonneg_left (hKv x) (by norm_num))
  · intro x
    change ‖(toDual ℝ Space).symm (fderiv ℝ c x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact hKc x

set_option maxHeartbeats 4300000 in
/-- Assemble the exact symmetric first-order and zeroth-order coefficients
for `(c²ϱ, ∇ψ)` on a compact time slab. The time moduli concern only the
background and its first spatial derivatives. -/
def physicalAcousticSlab {T : ℝ} (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) :
    SymmetricSlabCoefficients T AcousticFibre := by
  let d (t : ℝ) := divergence (v t)
  let k (t : ℝ) := gradient (c t)
  let A (t : ℝ) := fderiv ℝ (v t)
  let P (t : ℝ) (i : Fin 3) (x : Space) := acousticPrincipal (axis i) (c t x) (v t x)
  let Q (t : ℝ) (x : Space) := acousticLower (d t x) (k t x) (A t x)
  have hd (t : ℝ) (x : Space) : |d t x| ≤ 3*(Kv:ℝ) :=
    (diagonalSum_abs_le (A t x)).trans (mul_le_mul_of_nonneg_left (hKv t x) (by norm_num))
  have hk (t : ℝ) (x : Space) : ‖k t x‖ ≤ (Kc:ℝ) := by
    change ‖(toDual ℝ Space).symm (fderiv ℝ (c t) x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact hKc t x
  have hLd (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) (x : Space) :
      |d t x-d s x| ≤ ((3:ℝ≥0)*Ldv : ℝ≥0)*dist t s := by
    have he : d t x-d s x = ∑ i : Fin 3, (A t x - A s x) (axis i) i := by
      simp only [d,divergence,A,sub_apply,PiLp.sub_apply,Finset.sum_sub_distrib]
    rw [he]
    push_cast
    exact (diagonalSum_abs_le (A t x-A s x)).trans
      ((mul_le_mul_of_nonneg_left (hLdv t ht s hs x) (by norm_num)).trans_eq (by ring))
  have hLk (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) (x : Space) :
      ‖k t x-k s x‖ ≤ Ldc*dist t s := by
    change ‖(toDual ℝ Space).symm (fderiv ℝ (c t) x) -
      (toDual ℝ Space).symm (fderiv ℝ (c s) x)‖ ≤ _
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact hLdc t ht s hs x
  have hP (t : ℝ) (i : Fin 3) : MemLp (P t i) ∞ (volume : Measure Space) :=
    acousticPrincipal_coefficient_memLp (axis i) (hc t).continuous (hv t).continuous (hC t) (hV t)
  have hQ (t : ℝ) : MemLp (Q t) ∞ (volume : Measure Space) :=
    acousticPhysicalLowerMemLp (hc t) (hv t) (hKc t) (hKv t)
  have hQCont : ContinuousOn (fun t => spatialCoefficientL2 (hQ t)) (Icc 0 T) :=
    (acousticLower_coefficient_lipschitzOn hQ hLd hLk hLdv).continuousOn
  exact {
    principal := P
    principalMemLp := hP
    principalContinuous := fun i =>
      (acousticPrincipal_coefficient_lipschitzOn (axis i) (fun t => hP t i) hLc hLv).continuousOn
    principalSpatial := fun t _ i => acousticPrincipal_contDiff (axis i) (hc t) (hv t)
    principalSymmetric := fun t _ i x u w => acousticPrincipal_inner (axis i) (c t x) (v t x) u w
    principalBound := fun i => ((V:ℝ)+C)*‖axis i‖
    principalNorm := fun t _ i => acousticPrincipal_coefficient_norm_le (axis i) (hP t i) (hC t) (hV t)
    derivativeBound := fun i => ((Kv:ℝ)+Kc)*‖axis i‖
    derivativeBoundNonneg := fun i => by positivity
    principalDerivativeNorm := fun t _ i x => acousticPrincipal_fderiv_norm_le (axis i)
      ((hc t).differentiable one_ne_zero x) ((hv t).differentiable one_ne_zero x) (hKc t x) (hKv t x)
    lower := fun t => spatialCoefficientL2 (hQ t)
    lowerContinuous := hQCont
    lowerBound := 3*(Kv:ℝ)+2*(Kc:ℝ)+Kv
    lowerBoundNonneg := by positivity
    lowerNorm := fun t _ => acousticLower_coefficient_norm_le (hQ t) (hd t) (hk t) (hKv t)
  }

end ChaplyginBlowup.Acoustic
