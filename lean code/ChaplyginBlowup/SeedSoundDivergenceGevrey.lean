import ChaplyginBlowup.SeedMaterialQuotientGevrey
import ChaplyginBlowup.SoundMaterialQuotientFromSymmetric
import ChaplyginBlowup.SoundJetFormula

/-! The physical sound gradient and divergence of the prepared velocity
carry two Mach factors, uniformly in all spatial derivative orders. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

private theorem sup_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {A R B Q : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hAB : A ≤ B)
    (hRQ : R ≤ Q) (h : SpatialGevreySup f A R) : SpatialGevreySup f B Q := by
  intro l x
  exact (h l x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hAB (pow_le_pow_left₀ hR hRQ _) (pow_nonneg hR _) (hA.trans hAB)) (sq_nonneg _))

set_option maxHeartbeats 12600000 in
theorem exists_seedSoundGradientDivergence_gevrey {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ C Q : ℝ, 0 < C ∧ 0 ≤ Q ∧
      ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ 1 →
      ∀ {f d : Space → AcousticFibre}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ d →
      SpatialGevreyL2 f (A*μ) R → SpatialGevreyL2 d (B*μ^2) R →
      let W (x : Space) := soundRest+f x
      let c (x : Space) := (W x).fst
      let v (x : Space) := (W x).snd
      (∀ x, c x ∈ Icc ((2:ℝ)⁻¹) 2) →
      (∀ x, d x = ∑ i : Fin 3, soundPrincipal (axis i) (W x) (fderiv ℝ f x (axis i))) →
      SpatialGevreyL2 (gradient c) (C*μ^2) Q ∧
        SpatialGevreyL2 (divergence v) (C*μ^2) Q := by
  let P := WithLp.fstL 2 ℝ ℝ Space
  let V := WithLp.sndL 2 ℝ ℝ Space
  let K := max ‖P‖ ‖V‖
  have hK : 0 ≤ K := (norm_nonneg P).trans (le_max_left ..)
  obtain ⟨Hc,hHc,hC₀⟩ := exists_SpatialGevreySup_of_L2 (F := ℝ)
  obtain ⟨Hv,hHv,hV₀⟩ := exists_SpatialGevreySup_of_L2 (F := Space)
  let a := K*A
  let b := K*B
  let R₁ := 4*R
  let M := max Hc Hv*(1+8*R+(4*R)^2*4)*a
  have ha : 0 ≤ a := mul_nonneg hK hA
  have hb : 0 ≤ b := mul_nonneg hK hB
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  have hM : 0 ≤ M := by
    have hk : 0 ≤ max Hc Hv := hHc.le.trans (le_max_left ..)
    dsimp only [M]
    positivity
  obtain ⟨Cg,Qg,hCg,hQg,hG⟩ := exists_seedMaterialQuotient_gevrey (E := Space)
    (add_nonneg zero_le_one hM) hM ha hb hR₁
  obtain ⟨Cd,Qd,hCd,hQd,hD⟩ := exists_seedMaterialQuotient_gevrey (E := ℝ)
    (add_nonneg zero_le_one hM) hM ha hb hR₁
  refine ⟨max Cg Cd,max Qg Qd,hCg.trans_le (le_max_left ..),hQg.trans (le_max_left ..),?_⟩
  intro μ hμ hμ₁ f d hf hd hF hdF W c v hc hdEq
  have hW : ContDiff ℝ ∞ W := contDiff_const.add hf
  have hcD : ContDiff ℝ ∞ c := P.contDiff.comp hW
  have hvD : ContDiff ℝ ∞ v := V.contDiff.comp hW
  have hVeq : v = V ∘ f := funext fun x => by
    change (soundRest+f x).snd = (f x).snd
    exact zero_add _
  have hCeq : c = fun x => (1:ℝ)+(P ∘ f) x := rfl
  have hF' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : AcousticFibre →L[ℝ] E) (hL : ‖L‖ ≤ K) :
      SpatialGevreyL2 (L ∘ f) (a*μ) R := by
    apply spatialGevreyL2_mono (by positivity) hR _ le_rfl (hF.postcomp hf L)
    dsimp only [a]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hL (mul_nonneg hA hμ)
  have hdF' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : AcousticFibre →L[ℝ] E) (hL : ‖L‖ ≤ K) :
      SpatialGevreyL2 (L ∘ d) (b*μ^2) R₁ := by
    apply spatialGevreyL2_mono (by positivity) hR _ (by dsimp only [R₁]; linarith only [hR])
      (hdF.postcomp hd L)
    dsimp only [b]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hL (mul_nonneg hB (sq_nonneg μ))
  have hPK : ‖P‖ ≤ K := le_max_left ‖P‖ ‖V‖
  have hVK : ‖V‖ ≤ K := le_max_right ‖P‖ ‖V‖
  have hPv := hF' V hVK
  have hPc := hF' P hPK
  have hVs : SpatialGevreySup v (M*μ) (4*R₁) := by
    rw [hVeq]
    apply sup_mono (by positivity) hR₁ _ (by linarith only [hR₁])
      (hV₀ (mul_nonneg ha hμ) hR (V.contDiff.comp hf) hPv)
    dsimp only [M]
    calc
      _ = Hv*((1+8*R+(4*R)^2*4)*a*μ) := by ring
      _ ≤ max Hc Hv*((1+8*R+(4*R)^2*4)*a*μ) :=
        mul_le_mul_of_nonneg_right (le_max_right Hc Hv) (by positivity)
      _ = _ := by ring
  have hCs : SpatialGevreySup c (1+M) R₁ := by
    rw [hCeq]
    have h := (hC₀ (mul_nonneg ha hμ) hR (P.contDiff.comp hf) hPc).add_const
      (P.contDiff.comp hf) hR₁ (1:ℝ)
    apply sup_mono (by positivity) hR₁ _ le_rfl h
    rw [norm_one]
    refine add_le_add le_rfl ?_
    dsimp only [M]
    calc
      _ = (Hc*(1+8*R+(4*R)^2*4)*a)*μ := by ring
      _ ≤ Hc*(1+8*R+(4*R)^2*4)*a := mul_le_of_le_one_right (by positivity) hμ₁
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hVL : SpatialGevreyL2 v (a*μ) R₁ := by
    rw [hVeq]
    exact spatialGevreyL2_mono (mul_nonneg ha hμ) hR le_rfl (by dsimp only [R₁]; linarith only [hR]) hPv
  have hCL := spatialGevreyL2_mono (mul_nonneg ha hμ) hR le_rfl
    (show R ≤ R₁ by dsimp only [R₁]; linarith only [hR]) hPc
  have hs (x : Space) : gradient c x = (c x)⁻¹ • ((V ∘ d) x+fderiv ℝ v x (v x)) ∧
      divergence v x = (c x)⁻¹ • ((P ∘ d) x+fderiv ℝ (P ∘ f) x (v x)) := by
    have hcn : c x ≠ 0 := ((by norm_num : (0:ℝ) < 2⁻¹).trans_le (hc x).1).ne'
    have hEQ : d x = ∑ i : Fin 3, soundPrincipal (axis i) (W x) (fderiv ℝ W x (axis i)) := by
      have e : fderiv ℝ W x = fderiv ℝ f x := fderiv_const_add _
      rw [e]
      exact hdEq x
    have h := soundMaterialQuotients_of_symmetric_slice
      (hW.differentiable (by simp) x) (d x) hcn hEQ
    change gradient c x = _ ∧ divergence v x = (c x)⁻¹ • ((P ∘ d) x+fderiv ℝ c x (v x)) at h
    have he : fderiv ℝ c x = fderiv ℝ (P ∘ f) x := by rw [hCeq,fderiv_const_add]
    rw [he] at h
    exact h
  rw [show gradient c = _ from funext (fun x => (hs x).1),
      show divergence v = _ from funext (fun x => (hs x).2)]
  constructor
  · apply spatialGevreyL2_mono (by positivity) hQg
      (mul_le_mul_of_nonneg_right (le_max_left Cg Cd) (sq_nonneg μ)) (le_max_left Qg Qd)
    exact hG hμ hvD hvD (V.contDiff.comp hd) hcD hc hCs hVs hVL (hdF' V hVK)
  · apply spatialGevreyL2_mono (by positivity) hQd
      (mul_le_mul_of_nonneg_right (le_max_right Cg Cd) (sq_nonneg μ)) (le_max_right Qg Qd)
    exact hD hμ hvD (P.contDiff.comp hf) (P.contDiff.comp hd) hcD hc hCs hVs hCL (hdF' P hPK)

end ChaplyginBlowup.Seed
