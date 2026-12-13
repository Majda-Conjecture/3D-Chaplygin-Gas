import ChaplyginBlowup.SpatialDifferenceWeakConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The converse estimate for genuine spatial difference quotients. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions Topology RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private def translateSpatialTest (d : Space) (φ : SpatialTest K) : SpatialTest K :=
  ⟨(φ : Space → K) ∘ (d + ·), φ.contDiff.comp (contDiff_const.add contDiff_id),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addLeft d), fun _ _ => trivial⟩

private theorem spatialTestL2_translate (d : Space) (φ : SpatialTest K) :
    spatialTestL2 (translateSpatialTest d φ) = translateSpatialL2 d (spatialTestL2 φ) := by
  apply Lp.ext
  filter_upwards [spatialTestL2_ae (translateSpatialTest d φ),
    translateSpatialL2_ae d (spatialTestL2 φ),
    (measurePreserving_add_left (volume : Measure Space) d).quasiMeasurePreserving.ae
      (spatialTestL2_ae φ)] with x hx₁ hx₂ hx₃
  exact hx₁.trans (hx₃.symm.trans hx₂.symm)

private theorem lineDeriv_translateSpatialTest (e d : Space) (φ : SpatialTest K) :
    TestFunction.lineDerivCLM (k := ⊤) ℝ e (translateSpatialTest d φ) =
      translateSpatialTest d (TestFunction.lineDerivCLM (k := ⊤) ℝ e φ) := by
  ext1 x
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  change lineDeriv ℝ ((φ : Space → K) ∘ (d + ·)) x e =
    (TestFunction.lineDerivCLM (k := ⊤) ℝ e φ) (d + x)
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  have hτ : HasFDerivAt (d + ·) (ContinuousLinearMap.id ℝ Space) x := by
    simpa only [id_eq] using (hasFDerivAt_id (𝕜 := ℝ) x).const_add d
  have hφ : DifferentiableAt ℝ (φ : Space → K) (d + x) :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  rw [(hφ.comp x hτ.differentiableAt).lineDeriv_eq_fderiv, hφ.lineDeriv_eq_fderiv,
    fderiv_comp x hφ hτ.differentiableAt, hτ.fderiv, comp_id]

theorem translateSpatialL2_add (a b : Space) (u : HilbertSpatialL2 K) :
    translateSpatialL2 a (translateSpatialL2 b u) = translateSpatialL2 (a+b) u := by
  apply Lp.ext
  filter_upwards [translateSpatialL2_ae a (translateSpatialL2 b u),
    (measurePreserving_add_left (volume : Measure Space) a).quasiMeasurePreserving.ae
      (translateSpatialL2_ae b u),
    translateSpatialL2_ae (a+b) u] with x hx₁ hx₂ hx₃
  change translateSpatialL2 b u (a+x) = u (b+(a+x)) at hx₂
  exact hx₁.trans (hx₂.trans (by rw [hx₃, ← add_assoc, add_comm b a]))

theorem translateSpatialL2_zero (u : HilbertSpatialL2 K) :
    translateSpatialL2 0 u = u := by
  apply Lp.ext
  filter_upwards [translateSpatialL2_ae 0 u] with x hx
  simpa only [zero_add] using hx

private theorem inner_translateSpatialTest (d : Space) (u : HilbertSpatialL2 K) (φ : SpatialTest K) :
    ⟪translateSpatialL2 d u,spatialTestL2 φ⟫ =
      ⟪u,spatialTestL2 (translateSpatialTest (-d) φ)⟫ := by
  let L := translateSpatialL2 (E := K) d
  have h := L.inner_map_map u (L.symm (spatialTestL2 φ))
  rw [L.apply_symm_apply,
    show L.symm (spatialTestL2 φ) = translateSpatialL2 (-d) (spatialTestL2 φ) from
      translateSpatialL2_inverse d (spatialTestL2 φ), ← spatialTestL2_translate] at h
  exact h

theorem IsSpatialWeakDerivative.translate {e : Space} {u w : HilbertSpatialL2 K}
    (hw : IsSpatialWeakDerivative e u w) (d : Space) :
    IsSpatialWeakDerivative e (translateSpatialL2 d u) (translateSpatialL2 d w) := by
  intro φ
  rw [inner_translateSpatialTest, inner_translateSpatialTest, ← lineDeriv_translateSpatialTest]
  exact hw (translateSpatialTest (-d) φ)

private theorem hasDerivAt_translate_pairing (e : Space) (u w : HilbertSpatialL2 K)
    (hw : IsSpatialWeakDerivative e u w) (φ : SpatialTest K) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ⟪translateSpatialL2 (t • e) u,spatialTestL2 φ⟫)
      ⟪translateSpatialL2 (t • e) w,spatialTestL2 φ⟫ t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have h := spatialDifference_pairing_tendsto_zero e (translateSpatialL2 (t • e) u) φ
  rw [← hw.translate (t • e) φ] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change ⟪spatialDifference e s (translateSpatialL2 (t • e) u),spatialTestL2 φ⟫ =
    s⁻¹ • (⟪translateSpatialL2 ((t+s) • e) u,spatialTestL2 φ⟫ -
      ⟪translateSpatialL2 (t • e) u,spatialTestL2 φ⟫)
  rw [spatialDifference,real_inner_smul_left,inner_sub_left,translateSpatialL2_add,add_comm (s • e),← add_smul]
  rfl

set_option maxHeartbeats 1900000 in
/-- An actual weak derivative bounds every finite difference, with constant one. -/
theorem spatialDifference_norm_le_of_weakDerivative (e : Space) (u w : HilbertSpatialL2 K)
    (hw : IsSpatialWeakDerivative e u w) (h : ℝ) : ‖spatialDifference e h u‖ ≤ ‖w‖ := by
  let q := spatialDifference e h u
  by_cases hz : h = 0
  · simp only [hz,spatialDifference,inv_zero,zero_smul,norm_zero,norm_nonneg]
  have hPair (φ : SpatialTest K) : |⟪q,spatialTestL2 φ⟫| ≤ ‖w‖ * ‖spatialTestL2 φ‖ := by
    let f (t : ℝ) := ⟪translateSpatialL2 (t • e) u,spatialTestL2 φ⟫
    have hf (t : ℝ) : HasDerivAt f ⟪translateSpatialL2 (t • e) w,spatialTestL2 φ⟫ t :=
      hasDerivAt_translate_pairing e u w hw φ t
    have hB (t : ℝ) : ‖deriv f t‖ ≤ ‖w‖ * ‖spatialTestL2 φ‖ := by
      rw [(hf t).deriv,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans_eq (congrArg (· * ‖spatialTestL2 φ‖)
        ((translateSpatialL2 (t • e)).norm_map w))
    have hMean := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := (univ : Set ℝ)) (fun t _ => (hf t).differentiableAt)
      (fun t _ => hB t) convex_univ (mem_univ 0) (mem_univ h)
    rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hMean
    have hEq : ⟪q,spatialTestL2 φ⟫ = h⁻¹ * (f h - f 0) := by
      simp only [q,spatialDifference,real_inner_smul_left,inner_sub_left,f,zero_smul,translateSpatialL2_zero]
    rw [hEq,abs_mul,abs_inv]
    calc
      _ ≤ |h|⁻¹ * (‖w‖ * ‖spatialTestL2 φ‖ * |h|) :=
        mul_le_mul_of_nonneg_left hMean (inv_nonneg.mpr (abs_nonneg _))
      _ = _ := by field_simp [abs_ne_zero.mpr hz]
  have hClosed : IsClosed {v : HilbertSpatialL2 K | |⟪q,v⟫| ≤ ‖w‖ * ‖v‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hExtend : |⟪q,q⟫| ≤ ‖w‖ * ‖q‖ :=
    closure_minimal (s := range (spatialTestL2 (K := K)))
      (fun _ ⟨φ,hφ⟩ => hφ ▸ hPair φ) hClosed (denseRange_spatialTestL2 (K := K) q)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at hExtend
  by_cases hq : ‖q‖ = 0
  · exact hq ▸ norm_nonneg _
  · exact le_of_mul_le_mul_right hExtend (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq))


variable [CompleteSpace K]

set_option maxHeartbeats 1400000 in
/-- An actual weak directional derivative differentiates the translation orbit
strongly in the spatial Hilbert space. -/
theorem IsSpatialWeakDerivative.hasDerivAt_translate {e : Space}
    {u w : HilbertSpatialL2 K} (hw : IsSpatialWeakDerivative e u w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translateSpatialL2 (s • e) u)
      (translateSpatialL2 (t • e) w) t := by
  let W (s : ℝ) := translateSpatialL2 (s • e) w
  have hW : Continuous W := (continuous_translateSpatialL2 w).comp (continuous_id.smul continuous_const)
  let normPotential (s : ℝ) := ∫ r in 0..s, W r
  have hD (s : ℝ) : HasDerivAt normPotential (W s) s :=
    intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable 0 s)
      (hW.stronglyMeasurableAtFilter volume (𝓝 s)) hW.continuousAt
  have hEq (s : ℝ) : translateSpatialL2 (s • e) u = u + normPotential s := by
    apply ext_inner_right ℝ
    intro z
    refine (denseRange_spatialTestL2 (K := K)).induction_on z (isClosed_eq ?_ ?_) ?_
    · exact continuous_const.inner continuous_id
    · exact continuous_const.inner continuous_id
    · intro φ
      have ht : (∫ r in 0..s, ⟪W r,spatialTestL2 φ⟫) =
          ⟪translateSpatialL2 (s • e) u,spatialTestL2 φ⟫ - ⟪u,spatialTestL2 φ⟫ := by
        simpa only [zero_smul,translateSpatialL2_zero] using
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r _ => hasDerivAt_translate_pairing e u w hw φ r)
            ((hW.inner (show Continuous (fun _ : ℝ => spatialTestL2 φ) from continuous_const)).intervalIntegrable 0 s))
      rw [inner_add_left,real_inner_comm (spatialTestL2 φ) (normPotential s)]
      change ⟪translateSpatialL2 (s • e) u,spatialTestL2 φ⟫ =
        ⟪u,spatialTestL2 φ⟫ + (innerSL ℝ (spatialTestL2 φ)) (∫ r in 0..s, W r)
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hW.intervalIntegrable 0 s)]
      simp only [innerSL_apply_apply, real_inner_comm _ (spatialTestL2 φ)]
      change _ = _ + ∫ r in 0..s, ⟪W r,spatialTestL2 φ⟫
      rw [ht]
      ring
  simp_rw [hEq]
  exact (hD t).const_add u

/-- Weak spatial integration by parts for both Sobolev arguments. -/
theorem IsSpatialWeakDerivative.inner_parts {e : Space} {u u' v v' : HilbertSpatialL2 K}
    (hu : IsSpatialWeakDerivative e u u') (hv : IsSpatialWeakDerivative e v v') :
    ⟪u',v⟫ = -⟪u,v'⟫ := by
  have hD := HasDerivAt.inner ℝ (hu.hasDerivAt_translate 0) (hv.hasDerivAt_translate 0)
  simp only [zero_smul,translateSpatialL2_zero] at hD
  have hEq : (fun s : ℝ => ⟪translateSpatialL2 (s • e) u,translateSpatialL2 (s • e) v⟫) =
      fun _ => ⟪u,v⟫ := funext fun s => (translateSpatialL2 (s • e)).inner_map_map u v
  rw [hEq] at hD
  have h := hD.unique (hasDerivAt_const 0 ⟪u,v⟫)
  linarith only [h]

end ChaplyginBlowup
