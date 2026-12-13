import ChaplyginBlowup.Statement
import ChaplyginBlowup.SpatialCoefficientStrongLimit

/-! Reduction to integer Sobolev indices without changing the flow, data, or lifespan. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal FourierTransform

namespace ChaplyginBlowup
namespace Sobolev

private theorem weight_pos (s : ℝ) (ξ : Space) : 0 < weight s ξ :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem weight_continuous (s : ℝ) : Continuous (weight s) := by
  let a (ξ : Space) : ℝ := 1 + ‖(2 * Real.pi) • ξ‖^2
  have hScale : Continuous (fun ξ : Space => (2 * Real.pi : ℝ) • ξ) :=
    ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space).continuous
  have ha : Continuous a := continuous_const.add (hScale.norm.pow 2)
  have ha₀ (ξ : Space) : 0 < a ξ := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  change Continuous (fun ξ => a ξ ^ (s/2))
  exact ha.rpow_const (fun ξ => Or.inl (ha₀ ξ).ne')

private theorem weight_mono {s m : ℝ} (hsm : s ≤ m) (ξ : Space) : weight s ξ ≤ weight m ξ := by
  unfold weight
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
    (div_le_div_of_nonneg_right hsm (by norm_num))

private def lowerWeightField (s m : ℝ) (ξ : Space) : ℂ →L[ℝ] ℂ :=
  (weight s ξ / weight m ξ) • ContinuousLinearMap.id ℝ ℂ

private theorem lowerWeightField_norm_le_one {s m : ℝ} (hsm : s ≤ m) (ξ : Space) :
    ‖lowerWeightField s m ξ‖ ≤ 1 := by
  have hpos (ξ : Space) : 0 < weight m ξ := weight_pos m ξ
  have hNonneg : 0 ≤ weight s ξ / weight m ξ := div_nonneg (weight_pos s ξ).le (hpos ξ).le
  rw [lowerWeightField,norm_smul,Real.norm_of_nonneg hNonneg,norm_id,mul_one]
  exact (div_le_one (hpos ξ)).2 (weight_mono hsm ξ)

private theorem lowerWeightField_memLp {s m : ℝ} (hsm : s ≤ m) :
    MemLp (lowerWeightField s m) ∞ (volume : Measure Space) := by
  have hpos (ξ : Space) : 0 < weight m ξ := weight_pos m ξ
  have hC : Continuous (lowerWeightField s m) := by
    exact ((weight_continuous s).div (weight_continuous m) (fun ξ => (hpos ξ).ne')).smul continuous_const
  apply memLp_top_of_bound hC.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (lowerWeightField_norm_le_one hsm)

private def lowerTransform {s m : ℝ} (hsm : s ≤ m) : SpatialL2 →L[ℝ] SpatialL2 :=
  spatialCoefficientL2 (lowerWeightField_memLp hsm)

private theorem IsWeightedTransform.lower {s m : ℝ} (hsm : s ≤ m) {f g : SpatialL2}
    (hg : IsWeightedTransform m f g) : IsWeightedTransform s f (lowerTransform hsm g) := by
  filter_upwards [spatialCoefficientL2_ae (lowerWeightField_memLp hsm) g,hg] with ξ hξ hRep
  change lowerTransform hsm g ξ = weight s ξ • (𝓕 f) ξ
  change lowerTransform hsm g ξ = lowerWeightField s m ξ (g ξ) at hξ
  rw [hξ,hRep,lowerWeightField,smul_apply,id_apply,smul_smul,
    div_mul_cancel₀ _ (weight_pos m ξ).ne']

/-- Lower the order of the same weighted Fourier representative through a
multiplier of operator norm at most one. -/
theorem IsWeightedTransform.exists_lower_norm_le {s m : ℝ} (hsm : s ≤ m) {u g : SpatialL2}
    (h : IsWeightedTransform m u g) :
    ∃ lower : SpatialL2, IsWeightedTransform s u lower ∧ ‖lower‖ ≤ ‖g‖ := by
  refine ⟨lowerTransform hsm g,h.lower hsm,?_⟩
  have hNorm : ‖lowerTransform hsm‖ ≤ 1 :=
    spatialCoefficientL2_norm_le (lowerWeightField_memLp hsm) zero_le_one
      (Filter.Eventually.of_forall (lowerWeightField_norm_le_one hsm))
  exact ((lowerTransform hsm).le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg _) hNorm)

theorem IsWeightedTransform.physical_norm_le {s : ℝ} (hs : 0 ≤ s) {u g : SpatialL2}
    (h : IsWeightedTransform s u g) : ‖u‖ ≤ ‖g‖ := by
  obtain ⟨low,read,hLow⟩ := h.exists_lower_norm_le hs
  have same : low = 𝓕 u := by
    apply Lp.ext
    filter_upwards [read] with ξ hξ
    simpa only [weight,zero_div,Real.rpow_zero,one_smul] using hξ
  rw [same,Lp.norm_fourier_eq] at hLow
  exact hLow

/-- Continuous and differentiable time traces descend along the true Fourier weights. -/
theorem TimeRegularityOn.of_le {s m : ℝ} (hsm : s ≤ m) {I : Set ℝ} {f : ℝ → Space → ℝ}
    (h : TimeRegularityOn m I f) : TimeRegularityOn s I f := by
  obtain ⟨p,high,low,hh,hl,hp⟩ := h
  let A := lowerTransform hsm
  let B := lowerTransform (sub_le_sub_right hsm 1)
  refine ⟨p,A ∘ high,B ∘ low,A.continuous.comp_continuousOn hh,B.contDiff.comp_contDiffOn hl,?_⟩
  intro t ht
  obtain ⟨hphys,hhigh,hlow⟩ := hp t ht
  exact ⟨hphys,hhigh.lower hsm,hlow.lower (sub_le_sub_right hsm 1)⟩

/-- A continuously differentiable high-order profile supplies both of the
time traces in the statement of the theorem. -/
theorem TimeRegularityOn.of_contDiffWeighted {s : ℝ} {I : Set ℝ} {f : ℝ → Space → ℝ}
    (p g : ℝ → SpatialL2) (hg : ContDiffOn ℝ 1 g I)
    (h : ∀ t ∈ I, (⇑(p t)) =ᵐ[volume] (fun x => (f t x : ℂ)) ∧
      IsWeightedTransform s (p t) (g t)) : TimeRegularityOn s I f := by
  have hs : s - 1 ≤ s := by linarith
  refine ⟨p,g,lowerTransform hs ∘ g,hg.continuousOn,(lowerTransform hs).contDiff.comp_contDiffOn hg,?_⟩
  intro t ht
  exact ⟨(h t ht).1,(h t ht).2,(h t ht).2.lower hs⟩

end Sobolev

theorem hsSq_mono_order {s m : ℝ} (hsm : s ≤ m) (f : Space → ℝ) :
    hsSq s f ≤ hsSq m f := by
  unfold hsSq
  apply mul_le_mul_right
  apply lintegral_mono
  intro ξ
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) hsm) (sq_nonneg _)

theorem dataSize_mono_order {s m : ℝ} (hsm : s ≤ m) (d : Data) :
    dataSize s d ≤ dataSize m d := by
  unfold dataSize
  apply add_le_add
  · exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun _ _ => hsSq_mono_order hsm _) (by norm_num)
  · exact ENNReal.rpow_le_rpow (hsSq_mono_order hsm _) (by norm_num)

theorem Quantitative.of_le {s m η : ℝ} (hsm : s ≤ m)
    (h : Quantitative m η) : Quantitative s η := by
  obtain ⟨C,hC,hConstruct⟩ := h
  refine ⟨C,hC,fun ε he he₁ => ?_⟩
  obtain ⟨d,u,T,hex,hT⟩ := hConstruct ε he he₁
  exact ⟨d,u,T,{
    hex with
    small := (dataSize_mono_order hsm d).trans_lt hex.small
    sobolev := ⟨fun i => (hex.sobolev.1 i).of_le hsm,hex.sobolev.2.of_le hsm⟩
  },hT⟩

/-- The quantitative construction at integer orders suffices for the original theorem. -/
theorem theorem11_of_integer_quantitative
    (h : ∀ m : ℕ, 4 ≤ m → ∀ η : ℝ, 0 < η → Quantitative (m : ℝ) η) : Theorem11 := by
  apply theorem11_of_quantitative
  intro s _ η hη
  obtain ⟨m,hm⟩ := exists_nat_gt (max s 3)
  have hm₀ : 4 ≤ m := by
    have hThree : (3 : ℝ) < (m : ℝ) := (le_max_right s 3).trans_lt hm
    exact Nat.succ_le_of_lt (by exact_mod_cast hThree : 3 < m)
  exact (h m hm₀ η hη).of_le ((le_max_left s 3).trans hm.le)

/-- Even-order construction suffices, so both initial size and time traces
can use the same physical elliptic powers before descending in order. -/
theorem theorem11_of_even_quantitative
    (h : ∀ n : ℕ, 2 ≤ n → ∀ η : ℝ, 0 < η → Quantitative (2*(n:ℝ)) η) : Theorem11 := by
  apply theorem11_of_integer_quantitative
  intro m hm η hη
  have hOrder : (m:ℝ) ≤ 2*(m:ℝ) := by
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact (h m ((by decide : 2 ≤ 4).trans hm) η hη).of_le hOrder

end ChaplyginBlowup
