import ChaplyginBlowup.LinearEvolutionAtActivation

/-! Matching the actual activation value identifies the continued solution
with the original forced trajectory on its whole history. -/

noncomputable section

open Set ContinuousLinearMap
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0:ℝ) T,E →L[ℝ] E)}

set_option maxHeartbeats 6700000 in
theorem eqOn_of_forcedEquation_and_value (U : Evolution T hT B)
    {I : Set ℝ} (hI : I ⊆ Icc 0 T) (hConv : Convex ℝ I)
    (p q f : ℝ → E)
    (hp : ∀ t ∈ I, HasDerivWithinAt p (B (projIcc 0 T hT t) (p t)+f t) I t)
    (hq : ∀ t ∈ I, HasDerivWithinAt q (B (projIcc 0 T hT t) (q t)+f t) I t)
    {s : ℝ} (hs : s ∈ I) (hValue : p s = q s) : EqOn p q I := by
  let w (t : ℝ) := p t-q t
  let z (t : ℝ) := (traceExtension hT U.backward t) (w t)
  have hD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt z 0 I t := by
    let t₀ : Icc (0:ℝ) T := ⟨t,hI ht⟩
    have hBack := (U.backward_derivative t₀).mono hI
    have hDiff := (hp t ht).sub (hq t ht)
    have h := hBack.clm_apply hDiff
    have ht₀ : projIcc 0 T hT t = t₀ := projIcc_of_mem hT (hI ht)
    change HasDerivWithinAt z
      ((-((U.backward t₀).comp (B t₀))) (w t)+
        (U.backward (projIcc 0 T hT t)) ((B (projIcc 0 T hT t) (p t)+f t)-
          (B (projIcc 0 T hT t) (q t)+f t))) I t at h
    rw [ht₀] at h
    simp only [neg_apply,comp_apply,w,map_sub,add_sub_add_right_eq_sub] at h
    convert h using 1
    abel
  intro t ht
  have hz : z t = z s := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hD
      (fun t ht => by simp) hConv hs ht
    simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h
  have hz₀ : z s = 0 := by simp only [z,w,hValue,sub_self,map_zero]
  have htBack : (U.backward (projIcc 0 T hT t)) (p t-q t) = 0 := hz.trans hz₀
  have he := congrArg (U.forward (projIcc 0 T hT t)) htBack
  change ((U.forward (projIcc 0 T hT t)).comp (U.backward (projIcc 0 T hT t))) (p t-q t) =
    U.forward (projIcc 0 T hT t) 0 at he
  rw [U.forward_backward,id_apply,map_zero,sub_eq_zero] at he
  exact he

end EulerLinearDuhamel.Evolution
