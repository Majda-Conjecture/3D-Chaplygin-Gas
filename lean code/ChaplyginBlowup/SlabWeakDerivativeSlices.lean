import ChaplyginBlowup.AcousticWeakSpatialBalance
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Recover the spatial weak derivative on almost every time slice
from the slab distributional derivative. Use a countable dense set
of pairs of spatial tests and their directional derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private theorem integral_tensor_eq_integral_pairing {I : Set ℝ} (hI : MeasurableSet I)
    {u : SpaceTime → ℝ} {U : ℝ → HilbertSpatialL2 ℝ} {θ : ℝ → ℝ}
    (hθ : tsupport θ ⊆ I) (φ : SpatialTest ℝ)
    (hU : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, (U t : Space → ℝ) =ᵐ[volume] fun x => u (t,x))
    (hInt : Integrable (fun z : SpaceTime => u z*(θ z.1*φ z.2)) volume) :
    (∫ z : SpaceTime, u z*(θ z.1*φ z.2)) =
      ∫ t in I, θ t*⟪U t,spatialTestL2 φ⟫_ℝ := by
  change Integrable (fun z : SpaceTime => u z*(θ z.1*φ z.2))
    ((volume : Measure ℝ).prod (volume : Measure Space)) at hInt
  change (∫ z : SpaceTime, u z*(θ z.1*φ z.2) ∂((volume : Measure ℝ).prod (volume : Measure Space))) = _
  rw [integral_prod _ hInt,← integral_indicator hI]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hI).1 hU] with t ht
  by_cases htI : t ∈ I
  · rw [indicator_of_mem htI,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht htI,spatialTestL2_ae φ] with x hx hφ
    simp only [hx,hφ,Real.inner_apply]
    ring
  · have ht₀ : θ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => htI (hθ h))
    simp only [indicator_of_notMem htI,ht₀,zero_mul,mul_zero,integral_zero]

set_option maxHeartbeats 12500000 in
theorem IsSlabWeakSpatialDerivative.slices_of_memLp {T : ℝ} {e : Space}
    {u v : SpaceTime → ℝ} (h : IsSlabWeakSpatialDerivative (Ioo 0 T) e u v)
    {U V : ℝ → HilbertSpatialL2 ℝ}
    (hU : MemLp U 2 ((volume : Measure ℝ).restrict (Ioo 0 T)))
    (hV : MemLp V 2 ((volume : Measure ℝ).restrict (Ioo 0 T)))
    (hU₀ : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
      (U t : Space → ℝ) =ᵐ[volume] fun x => u (t,x))
    (hV₀ : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
      (V t : Space → ℝ) =ᵐ[volume] fun x => v (t,x)) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T), IsSpatialWeakDerivative e (U t) (V t) := by
  classical
  let I := Ioo (0:ℝ) T
  let τ := (volume : Measure ℝ).restrict I
  let H := HilbertSpatialL2 ℝ
  let D (φ : SpatialTest ℝ) := TestFunction.lineDerivCLM (k := ⊤) ℝ e φ
  let P (φ : SpatialTest ℝ) : H × H := (spatialTestL2 φ,spatialTestL2 (D φ))
  let A (t : ℝ) (w : H × H) := ⟪V t,w.1⟫_ℝ+⟪U t,w.2⟫_ℝ
  letI : IsFiniteMeasure τ := ⟨by simp [τ,I,Real.volume_Ioo]⟩
  have hI : IsOpen I := isOpen_Ioo
  have hEach (φ : SpatialTest ℝ) : ∀ᵐ t ∂τ, A t (P φ) = 0 := by
    have hMem (F : ℝ → H) (hF : MemLp F 2 τ) (y : H) :
        MemLp (fun t => ⟪F t,y⟫_ℝ) 2 τ := by
      have hEq : (fun t => ⟪F t,y⟫_ℝ) = (innerSL ℝ y) ∘ F :=
        funext fun t => real_inner_comm y (F t)
      rw [hEq]
      exact (innerSL ℝ y).comp_memLp' hF
    have hLp : MemLp (fun t => A t (P φ)) 2 τ :=
      (hMem V hV (spatialTestL2 φ)).add (hMem U hU (spatialTestL2 (D φ)))
    have hLoc : LocallyIntegrableOn (fun t => A t (P φ)) I volume :=
      (show IntegrableOn (fun t => A t (P φ)) I volume from hLp.integrable (by norm_num)).locallyIntegrableOn
    refine (ae_restrict_iff' hI.measurableSet).2 (hI.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc ?_)
    intro θ hθ hK hS
    let G (ψ : SpatialTest ℝ) (z : SpaceTime) := θ z.1*ψ z.2
    have hGs (ψ : SpatialTest ℝ) : ContDiff ℝ ∞ (G ψ) :=
      (hθ.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
    have hSupp (ψ : SpatialTest ℝ) : tsupport (G ψ) ⊆ tsupport θ ×ˢ tsupport (ψ : Space → ℝ) := by
      apply closure_minimal _ (isClosed_tsupport _ |>.prod (isClosed_tsupport _))
      intro z hz
      have hz' := mul_ne_zero_iff.mp (Function.mem_support.mp hz)
      exact ⟨subset_tsupport _ hz'.1,subset_tsupport _ hz'.2⟩
    have hGK (ψ : SpatialTest ℝ) : HasCompactSupport (G ψ) :=
      (hK.isCompact.prod ψ.hasCompactSupport.isCompact).of_isClosed_subset (isClosed_tsupport _) (hSupp ψ)
    have hGT (ψ : SpatialTest ℝ) : tsupport (G ψ) ⊆ Prod.fst ⁻¹' I :=
      fun z hz => hS ((hSupp ψ hz).1)
    have hDer : directional (0,e) (G φ) = G (D φ) := by
      funext z
      have hF := ((hθ.differentiable (by simp) z.1).hasFDerivAt.comp z
        (fst ℝ ℝ Space).hasFDerivAt)
      have hG := ((φ.contDiff.differentiable (by simp) z.2).hasFDerivAt.comp z
        (snd ℝ ℝ Space).hasFDerivAt)
      have hEq := (hF.mul hG).fderiv
      change fderiv ℝ (G φ) z (0,e) = θ z.1*D φ z.2
      rw [show fderiv ℝ (G φ) z = _ from hEq]
      have hφ : D φ z.2 = fderiv ℝ (φ : Space → ℝ) z.2 e := by
        have hEq : D φ z.2 = lineDeriv ℝ (φ : Space → ℝ) z.2 e :=
          TestFunction.lineDerivCLM_apply_of_le (by simp)
        exact hEq.trans (φ.contDiff.differentiable (by simp) z.2).lineDeriv_eq_fderiv
      simp [hφ,smul_apply,comp_apply]
    have hTest := h.test_eq (G φ) (hGs φ) (hGK φ) (hGT φ)
    rw [hDer] at hTest
    have h₁ := integral_tensor_eq_integral_pairing hI.measurableSet hS φ hV₀
      (h.integrable_test (hGs φ).continuous (hGK φ) (hGT φ)).2
    have h₂ := integral_tensor_eq_integral_pairing hI.measurableSet hS (D φ) hU₀
      (h.integrable_test (hGs (D φ)).continuous (hGK (D φ)) (hGT (D φ))).1
    change (∫ z, v z*G φ z) = -(∫ z, u z*G (D φ) z) at hTest
    rw [h₁,h₂] at hTest
    have hθzero : (∫ t, θ t • A t (P φ)) = ∫ t in I, θ t • A t (P φ) := by
      rw [← integral_indicator hI.measurableSet]
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ I
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        change θ t • A t (P φ) = 0
        rw [image_eq_zero_of_notMem_tsupport (fun hs => ht (hS hs)),zero_smul]
    have hθb : MemLp θ ∞ τ := hθ.continuous.memLp_of_hasCompactSupport hK
    rw [hθzero]
    change (∫ t in I, θ t*(⟪V t,spatialTestL2 φ⟫_ℝ+⟪U t,spatialTestL2 (D φ)⟫_ℝ)) = 0
    simp only [mul_add]
    have hIntV : Integrable (fun t => θ t*⟪V t,spatialTestL2 φ⟫_ℝ) τ :=
      ((hMem V hV (spatialTestL2 φ)).integrable (by norm_num)).mul_of_top_right hθb
    have hIntU : Integrable (fun t => θ t*⟪U t,spatialTestL2 (D φ)⟫_ℝ) τ :=
      ((hMem U hU (spatialTestL2 (D φ))).integrable (by norm_num)).mul_of_top_right hθb
    rw [show (∫ t in I, θ t*⟪V t,spatialTestL2 φ⟫_ℝ+θ t*⟪U t,spatialTestL2 (D φ)⟫_ℝ) =
      (∫ t in I, θ t*⟪V t,spatialTestL2 φ⟫_ℝ)+(∫ t in I, θ t*⟪U t,spatialTestL2 (D φ)⟫_ℝ)
      from integral_add hIntV hIntU]
    linarith only [hTest]
  letI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : SecondCountableTopology H := by
    change SecondCountableTopology (Lp ℝ 2 (volume : Measure Space))
    exact Lp.SecondCountableTopology
  have hSep : TopologicalSpace.IsSeparable (range P) :=
    (TopologicalSpace.isSeparable_univ_iff.mpr (inferInstance : TopologicalSpace.SeparableSpace (H×H))).mono
      (subset_univ _)
  obtain ⟨S,hSP,hSc,hDense⟩ := hSep.exists_countable_dense_subset
  letI : Countable ↥S := hSc.to_subtype
  have hS (y : S) : ∀ᵐ t ∂τ, A t y = 0 := by
    obtain ⟨φ,hφ⟩ := hSP y.property
    simpa only [hφ] using hEach φ
  filter_upwards [ae_all_iff.mpr hS] with t ht
  let Z := {y : H × H | A t y = 0}
  have hClosed : IsClosed Z :=
    isClosed_eq ((continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)) continuous_const
  have hSZ : S ⊆ Z := fun y hy => ht ⟨y,hy⟩
  intro φ
  have hZero : A t (P φ) = 0 := closure_minimal hSZ hClosed (hDense (mem_range_self φ))
  exact eq_neg_of_add_eq_zero_left hZero

end ChaplyginBlowup.Acoustic
