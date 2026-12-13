import ChaplyginBlowup.SeedLogSoundGradientGevrey
import ChaplyginBlowup.SeedSoundDivergenceGevrey

/-! The two Mach factors in the logarithmic gradient are recovered
from the actual prepared sound equation and its time derivative. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 20000000 in
theorem exists_preparedLogSoundGradient_machGevrey {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {T t μ : ℝ} (hT : 0 < T), t ∈ Icc 0 T → 0 ≤ μ → μ ≤ 1 →
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      ∀ (c : SpaceTime → ℝ) (f d : Space → AcousticFibre),
        ContDiffOn ℝ ∞ c S → (∀ z ∈ S, c z ∈ Icc ((2:ℝ)⁻¹) 2) →
        ContDiff ℝ ∞ f → ContDiff ℝ ∞ d →
        (∀ x, c (t,x) = (soundRest+f x).fst) →
        (∀ x, fderivWithin ℝ c S (t,x) (1,0) = (d x).fst) →
        (∀ x, d x = ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+f x)
          (fderiv ℝ f x (axis i))) →
        SpatialGevreyL2 f (A*μ) R → SpatialGevreyL2 d (B*μ^2) R →
        ContDiffOn ℝ ∞ (seedLogSoundGradient c) S ∧
        SpatialGevreySup (fun x => seedLogSoundGradient c (t,x)) (C*μ^2) Q ∧
        SpatialGevreySup (fun x => fderivWithin ℝ (seedLogSoundGradient c) S (t,x) (1,0)) (C*μ^2) Q := by
  obtain ⟨Cg,Qg,hCg,hQg,hGd⟩ := exists_seedSoundGradientDivergence_gevrey hA hB hR.le
  obtain ⟨M,hM,hSup⟩ := exists_SpatialGevreySup_of_L2 (F := ℝ)
  obtain ⟨N,hN,hGradSup⟩ := exists_SpatialGevreySup_of_L2 (F := Space)
  let P := WithLp.fstL 2 ℝ ℝ Space
  let J := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let U := max R Qg
  let L := 1+M*(1+8*U+(4*U)^2*4)*‖P‖*A
  let V := N*(1+8*U+(4*U)^2*4)*‖J‖*Cg
  let W := M*(1+8*U+(4*U)^2*4)*‖P‖*B
  have hU : 0 < U := hR.trans_le (le_max_left _ _)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  obtain ⟨C,Q,hC,hQ,hLog⟩ := exists_seedLogSoundGradient_machGevrey hL hV hW
    (show 0 < 4*U by positivity) (P := 2) (by norm_num)
  refine ⟨C,Q,hC,hQ,?_⟩
  intro T t μ hT ht hμ hμ₁ S c f d hc hRange hf hd hRead hReadₜ hEquation hF hD
  let c₀ (x : Space) := c (t,x)
  have hcs : ContDiff ℝ ∞ c₀ := contDiffOn_univ.mp (hc.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hcEq : c₀ = fun x => (1:ℝ)+(P ∘ f) x := funext hRead
  have hcRg : ∀ x, (soundRest+f x).fst ∈ Icc ((2:ℝ)⁻¹) 2 := fun x => hRead x ▸ hRange (t,x) ⟨ht,mem_univ x⟩
  obtain ⟨hGrad,_⟩ := hGd hμ hμ₁ hf hd hF hD hcRg hEquation
  have hGrad₀ : SpatialGevreyL2 (gradient c₀) (Cg*μ^2) U := by
    have hcEq' : c₀ = fun x => (soundRest+f x).fst := funext hRead
    rw [hcEq']
    exact spatialGevreyL2_mono (by positivity) hQg le_rfl (le_max_right _ _) hGrad
  have hGradD : ContDiff ℝ ∞ (gradient c₀) :=
    (toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp (hcs.fderiv_right (m := ∞) (by simp))
  have hGradₛ := hGradSup (mul_nonneg hCg.le (sq_nonneg μ)) hU.le hGradD hGrad₀
  have hJac₀ := hGradₛ.postcomp hGradD J
  have hJac : SpatialGevreySup (fderiv ℝ (fun x => c (t,x))) (V*μ^2) (4*U) := by
    have he : J ∘ gradient c₀ = fderiv ℝ c₀ := funext fun _ => toDual_gradient
    rw [he] at hJac₀
    have hSize : ‖J‖*(N*(1+8*U+(4*U)^2*4)*(Cg*μ^2)) = V*μ^2 := by dsimp only [V]; ring
    rw [hSize] at hJac₀
    exact hJac₀
  have hSupProj {u : Space → AcousticFibre} {D : ℝ} (hD : 0 ≤ D)
      (hu : ContDiff ℝ ∞ u) (hU₀ : SpatialGevreyL2 u D R) :
      SpatialGevreySup (P ∘ u) (M*(1+8*U+(4*U)^2*4)*‖P‖*D) (4*U) := by
    have h₀ := spatialGevreyL2_mono (by positivity) hR.le le_rfl (le_max_left R Qg)
      (hU₀.postcomp hu P)
    simpa only [mul_assoc] using hSup (mul_nonneg (norm_nonneg P) hD) hU.le
      (P.contDiff.comp hu) h₀
  have hcBound : SpatialGevreySup (fun x => c (t,x)) L (4*U) := by
    rw [show (fun x => c (t,x)) = c₀ from rfl,hcEq]
    have h₀ := (hSupProj (mul_nonneg hA hμ) hf hF).add_const
      (P.contDiff.comp hf) (by positivity : 0 ≤ 4*U) (1:ℝ)
    apply spatialGevreySup_mono (by positivity) (by positivity) ?_ le_rfl h₀
    rw [norm_one]
    dsimp only [L]
    have he : M*(1+8*U+(4*U)^2*4)*‖P‖*(A*μ) = (M*(1+8*U+(4*U)^2*4)*‖P‖*A)*μ := by ring
    rw [he]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hμ₁)
  have hcₜBound : SpatialGevreySup (fun x => fderivWithin ℝ c S (t,x) (1,0)) (W*μ^2) (4*U) := by
    rw [show (fun x => fderivWithin ℝ c S (t,x) (1,0)) = P ∘ d from funext hReadₜ]
    simpa only [W,mul_assoc] using hSupProj (mul_nonneg hB (sq_nonneg μ)) hd hD
  exact hLog hT ht hμ hμ₁ c hc hRange hcBound hJac hcₜBound

end ChaplyginBlowup.Seed
