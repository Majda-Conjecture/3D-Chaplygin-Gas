import ChaplyginBlowup.OpenAIGeometry.LpParameterIntegral
import ChaplyginBlowup.SeedClosedAngularParameterJets
import ChaplyginBlowup.SeedGevreySpatialShift

/-! Averaging the actual mean-equation source over one angle period keeps
its uniform physical-space Gevrey L² estimate without changing radius. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace ChaplyginBlowup.Seed
open Angle

theorem spatialGevreyL2_angleAverage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p A R : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hR : 0 ≤ R)
    {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (g : ∀ β ∈ Icc (0:ℝ) p, SpatialGevreyL2 (fun x => F (x,β)) A R) :
    SpatialGevreyL2 (fun x => averageOf p (fun β => F (x,β))) A R := by
  intro l
  let word := l.map axis
  let G (z : ℝ × Space) := orderedDerivative word (fun x => F (x,z.1)) z.2
  let B := A*R^l.length*(l.length.factorial:ℝ)^2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let S := (univ : Set Space)
  have normal (f : Space → E) (x : Space) : orderedDerivativeWithin S word f x = orderedDerivative word f x :=
    orderedDerivativeWithin_eqOn_open isOpen_univ Subset.rfl word f (mem_univ x)
  have hG : Continuous G := by
    let joint := orderedDerivativeWithin (S ×ˢ (univ : Set ℝ)) (word.map fun d => (d,0)) F
    have hc : Continuous joint := continuousOn_univ.mp (by
      simpa only [joint,S,univ_prod_univ] using (orderedDerivativeWithin_contDiffOn
        (uniqueDiffOn_univ.prod uniqueDiffOn_univ) hF.contDiffOn (word.map fun d => (d,0))).continuousOn)
    apply (hc.comp (continuous_snd.prodMk continuous_fst)).congr
    intro w
    exact ((parameterWord_slice uniqueDiffOn_univ hF.contDiffOn word w.1 (mem_univ w.2)).symm).trans (normal _ _)
  obtain ⟨hm,hn⟩ := EulerLpParameterIntegral.intervalIntegral_memLp_and_bound p hp.le volume G hG.aestronglyMeasurable B hB (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have d := g s hs l
    exact ⟨d.1,(toReal_eLpNorm d.1.1).trans_le d.2⟩)
  let Z (x : Space) := ∫ β in 0..p, G (β,x)
  have ff : orderedDerivative word (fun x => averageOf p (fun β => F (x,β))) = p⁻¹ • Z := by
    funext x
    rw [← normal,orderedDerivativeWithin_angleAverage isClosed_univ convex_univ uniqueDiffOn_univ hp.le hF.contDiffOn word (mem_univ x)]
    unfold averageOf
    change p⁻¹ • (∫ β in 0..p, orderedDerivativeWithin univ word (fun y => F (y,β)) x) = p⁻¹ • (∫ β in 0..p, orderedDerivative word (fun y => F (y,β)) x)
    congr 1
    apply intervalIntegral.integral_congr
    intro β _
    exact normal _ _
  change MemLp (orderedDerivative word _) 2 volume ∧ lpNorm (orderedDerivative word _) 2 volume ≤ B
  rw [ff]
  refine ⟨hm.const_smul p⁻¹,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have h : lpNorm Z 2 volume ≤ p*B := (toReal_eLpNorm hm.1).symm.trans_le hn
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)).trans_eq (inv_mul_cancel_left₀ hp.ne' B)

end ChaplyginBlowup.Seed
