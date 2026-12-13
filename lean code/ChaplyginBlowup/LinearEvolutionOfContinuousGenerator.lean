import ChaplyginBlowup.BoundedSlabEvolution
import ChaplyginBlowup.OpenAIGeometry.LinearDuhamel

/-! A continuous generator gives a genuine two-time evolution by solving
the left and right equations for the same fundamental operator. -/

noncomputable section

open Set ContinuousLinearMap
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "End" => E →L[ℝ] E

set_option maxHeartbeats 7500000 in
theorem exists_of_continuousGenerator
    {T : ℝ} (hT : 0 ≤ T) (B : Trace T (E →L[ℝ] E)) :
    ∃ U : Evolution T hT B, U.forward (leftEndpoint hT) = ContinuousLinearMap.id ℝ E := by
  let P : End →L[ℝ] End →L[ℝ] End := compL ℝ E E E
  let b : ℝ → End := traceExtension hT B
  let a (t : ℝ) : End →L[ℝ] End := P (b t)
  let d (t : ℝ) : End →L[ℝ] End := -P.flip (b t)
  have ha_app (t : ℝ) (X : End) : a t X = b t*X := by
    simp only [a,P,compL_apply,ContinuousLinearMap.mul_def]
  have hd_app (t : ℝ) (X : End) : d t X = -(X*b t) := by
    simp only [d,P,neg_apply,flip_apply,compL_apply,ContinuousLinearMap.mul_def]
  have hb : Continuous b := B.continuous.comp continuous_projIcc
  have ha : Continuous a := P.continuous.comp hb
  have hd : Continuous d := (P.flip.continuous.comp hb).neg
  obtain ⟨F,hF₀,hF',_⟩ := exists_boundedSlabEvolution hT a (fun _ => (0:End))
    ha.continuousOn continuousOn_const (1:End)
  obtain ⟨G,hG₀,hG',_⟩ := exists_boundedSlabEvolution hT d (fun _ => (0:End))
    hd.continuousOn continuousOn_const (1:End)
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt F (b t*F t) t := by
    simpa only [add_zero,ha_app] using hF' t ht
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt G (-(G t*b t)) t := by
    simpa only [add_zero,hd_app] using hG' t ht
  have hGF₀ : G 0*F 0 = 1 := by rw [hG₀,hF₀,mul_one]
  have hGF (t : ℝ) (ht : t ∈ Icc 0 T) : G t*F t = 1 := by
    have hDer (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt (fun r => G r*F r) (0:End) (Icc 0 T) s := by
      have h := (hG s hs).mul (hF s hs)
      rw [neg_mul,mul_assoc,neg_add_cancel] at h
      exact h.hasDerivWithinAt
    have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) hDer (fun _ _ => norm_zero.le) ⟨le_rfl,hT⟩ ht
    rw [hGF₀,zero_mul] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  obtain ⟨V,_,_,hUnique⟩ := exists_boundedSlabEvolution hT (fun t => a t+d t)
    (fun _ => (0:End)) (ha.add hd).continuousOn continuousOn_const (1:End)
  have hFG₀ : F 0*G 0 = 1 := by rw [hF₀,hG₀,mul_one]
  have hFG (t : ℝ) (ht : t ∈ Icc 0 T) : F t*G t = 1 := by
    have hA (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt (fun r => F r*G r) ((a s+d s) (F s*G s)+0) s := by
      have hd₁ := (hF s hs).mul (hG s hs)
      simp only [add_apply,ha_app,hd_app,mul_assoc,add_zero]
      rw [mul_assoc (b s) (F s) (G s),mul_neg] at hd₁
      exact hd₁
    have hI (s : ℝ) (_hs : s ∈ Icc 0 T) :
        HasDerivAt (fun _ : ℝ => (1:End)) ((a s+d s) 1+0) s := by
      simpa only [add_apply,ha_app,hd_app,mul_one,one_mul,add_neg_cancel,add_zero] using
        hasDerivAt_const s (1:End)
    exact (hUnique (fun r => F r*G r) hFG₀ hA ht).trans
      (hUnique (fun _ => (1:End)) rfl hI ht).symm
  let F₀ : Trace T End := ⟨fun t => F t,continuousOn_iff_continuous_domRestrict.mp
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)⟩
  let G₀ : Trace T End := ⟨fun t => G t,continuousOn_iff_continuous_domRestrict.mp
    (fun t ht => (hG t ht).continuousAt.continuousWithinAt)⟩
  refine ⟨⟨F₀,G₀,fun t => hFG t t.property,fun t => hGF t t.property,?_⟩,hF₀⟩
  intro t
  have hd₀ := (hF t t.property).hasDerivWithinAt (s := Icc 0 T)
  rw [show b t = B t by simp only [b,traceExtension,projIcc_of_mem hT t.property]] at hd₀
  exact hd₀.congr_of_mem (fun s hs => by
    simp only [extendPath,traceExtension,projIcc_of_mem hT hs]
    rfl) t.property

end EulerLinearDuhamel.Evolution
