import ChaplyginBlowup.AcousticSpatialConvolutionFlux
import ChaplyginBlowup.AcousticMollifiedForcing

/-! The actual rates from pure spatial convolution use the original
coefficients and ordinary commutator sources. The annular source only
undergoes the same convolution. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution

namespace ChaplyginBlowup.Acoustic

open Helmholtz

private theorem spatialConvolution_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (κ : ScalarTest) {u w : Space → E}
    (hu : LocallyIntegrable u volume) (hw : LocallyIntegrable w volume) :
    spatialConvolution κ (u+w) = spatialConvolution κ u + spatialConvolution κ w := by
  let B := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
  funext x
  have hI (F : Space → E) (hF : LocallyIntegrable F volume) :
      Integrable (fun y => κ (x-y) • F y) volume :=
    κ.hasCompactSupport.convolutionExists_right B hF κ.continuous x
  change (∫ y, κ (x-y) • (u y+w y)) = (∫ y, κ (x-y) • u y) + ∫ y, κ (x-y) • w y
  simp only [smul_add]
  exact integral_add (hI u hu) (hI w hw)

/-- Split the actual mollified spatial rates. The divergence of the
vector-flux commutator stays in the ordinary pressure source. -/
theorem spatialConvolution_acoustic_flux_split (κ : ScalarTest)
    {c p f g G H : Space → ℝ} {v q : Space → Space}
    (hc : ContDiff ℝ 1 c) (hn : ∀ x, c x ≠ 0) (hv : ContDiff ℝ 1 v)
    (hp : LocallyIntegrable p volume) (hq : LocallyIntegrable q volume)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hG : LocallyIntegrable G volume) (hH : LocallyIntegrable H volume) :
    let A (x : Space) := vectorFlux (c x) (v x) (q x) (p x)
    let B (x : Space) := scalarFlux (c x) (v x) (q x) (p x)
    LocallyIntegrable A volume → LocallyIntegrable B volume →
    let P := spatialConvolution κ p
    let Q := spatialConvolution κ q
    let A₁ (x : Space) := vectorFlux (c x) (v x) (Q x) (P x)
    let B₁ (x : Space) := scalarFlux (c x) (v x) (Q x) (P x)
    let E := spatialConvolution κ A-A₁
    let F := spatialConvolution κ B-B₁
    (∀ x, divergence (spatialConvolution κ A) x+spatialConvolution κ (G+H) x =
      divergence A₁ x+(spatialConvolution κ G x+divergence E x)+spatialConvolution κ H x) ∧
    spatialConvolution κ (B+(f+g)) = B₁+(spatialConvolution κ f+F)+spatialConvolution κ g := by
  intro A B hA hB P Q A₁ B₁ E F
  have hP₁ := (spatialConvolution_smooth_of_locallyIntegrable κ hp).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hQ₁ := (spatialConvolution_smooth_of_locallyIntegrable κ hq).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hA₁ : ContDiff ℝ 1 A₁ := ((hc.inv hn).smul hQ₁).sub (hP₁.smul hv)
  have hJ : ContDiff ℝ 1 (spatialConvolution κ A) :=
    (spatialConvolution_smooth_of_locallyIntegrable κ hA).of_le (by simp)
  constructor
  · intro x
    have hDiv : divergence E x = divergence (spatialConvolution κ A) x - divergence A₁ x := by
      simp only [E,divergence,fderiv_sub (hJ.differentiable (by simp) x)
        (hA₁.differentiable (by simp) x),sub_apply,PiLp.sub_apply,Finset.sum_sub_distrib]
    rw [hDiv,spatialConvolution_add κ hG hH,Pi.add_apply]
    ring
  · rw [spatialConvolution_add κ hB (hf.add hg),spatialConvolution_add κ hf hg]
    funext x
    simp only [F,Pi.add_apply,Pi.sub_apply]
    ring

end ChaplyginBlowup.Acoustic
