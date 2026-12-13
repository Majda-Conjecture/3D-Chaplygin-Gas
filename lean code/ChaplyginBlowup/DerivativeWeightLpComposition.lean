import ChaplyginBlowup.DerivativeWeightComposition
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The same partition estimate in the weighted physical Lp norm.
Only the outer profile derivative is measured on the phase graph.
The derivatives of the graph are bounded pointwise. -/

noncomputable section

open Filter MeasureTheory Set Finset EulerGevreyComposition
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.DerivativeWeight

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 11500000 in
theorem eLpNorm_iteratedFDerivWithin_comp_le_weight {f : E → F} {g : F → G}
    {s : Set E} {t : Set F} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hst : MapsTo f s t) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    (μ : Measure E) (hμ : ∀ᵐ x ∂μ, x ∈ s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (spatialWeight : E → ℝ)
    {A C D R S : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hF : ∀ n, 0 < n → ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n f s x‖ ≤ D*weight n A R)
    (mG : ∀ n, AEStronglyMeasurable (fun x => spatialWeight x • iteratedFDerivWithin ℝ n g t (f x)) μ)
    (hG : ∀ n, eLpNorm (fun x => spatialWeight x • iteratedFDerivWithin ℝ n g t (f x)) p μ ≤
      ENNReal.ofReal (C*weight n A S)) (m : ℕ) :
    eLpNorm (fun x => spatialWeight x • iteratedFDerivWithin ℝ m (g ∘ f) s x) p μ ≤
      ENNReal.ofReal (C*weight m A (R*(D*S+2)*Real.exp A)) := by
  let k (c : OrderedFinpartition m) := ∏ i, D*weight (c.partSize i) A R
  let H (c : OrderedFinpartition m) (x : E) := ‖spatialWeight x • iteratedFDerivWithin ℝ c.length g t (f x)‖
  let U (c : OrderedFinpartition m) := k c • H c
  have hk (c : OrderedFinpartition m) : 0 ≤ k c := by
    dsimp only [k]
    unfold weight
    positivity
  have hDom :
      eLpNorm (fun x => spatialWeight x • iteratedFDerivWithin ℝ m (g ∘ f) s x) p μ ≤
        eLpNorm (∑ c : OrderedFinpartition m, U c) p μ := by
    apply eLpNorm_mono_ae_real
    filter_upwards [hμ] with x hx
    let v := ftaylorSeriesWithin ℝ f s x
    let u := ftaylorSeriesWithin ℝ g t (f x)
    have hm : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
    rw [iteratedFDerivWithin_comp (hg (f x) (hst hx)) (hf x hx) ht hs hx hst hm,norm_smul,Finset.sum_apply]
    change ‖spatialWeight x‖ * ‖u.taylorComp v m‖ ≤ _
    calc
      _ ≤ ‖spatialWeight x‖*(∑ c : OrderedFinpartition m, ‖u.compAlongOrderedFinpartition v c‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ c : OrderedFinpartition m, ‖spatialWeight x‖*‖u.compAlongOrderedFinpartition v c‖ :=
        Finset.mul_sum _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro c _
        have hK : (∏ i, ‖v (c.partSize i)‖) ≤ k c :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun i _ => hF _ (c.partSize_pos i) x hx)
        have h := (c.norm_compAlongOrderedFinpartition_le (u c.length) (fun i => v (c.partSize i))).trans
          (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
        calc
          _ ≤ ‖spatialWeight x‖*(‖u c.length‖*k c) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ = U c x := by
            simp only [U,H,Pi.smul_apply,smul_eq_mul,norm_smul,u,ftaylorSeriesWithin]
            ring
  have hEach (c : OrderedFinpartition m) :
      eLpNorm (U c) p μ ≤ ENNReal.ofReal ((C*weight c.length A S)*k c) := by
    change eLpNorm (k c • H c) p μ ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (hk c),
      show H c = (fun x => ‖spatialWeight x • iteratedFDerivWithin ℝ c.length g t (f x)‖) from rfl,
      eLpNorm_norm,mul_comm (C*weight c.length A S),ENNReal.ofReal_mul (hk c)]
    exact mul_le_mul' le_rfl (hG c.length)
  refine hDom.trans ((eLpNorm_sum_le (f := U) (s := (univ : Finset (OrderedFinpartition m)))
    (fun c _ => (mG c.length).norm.const_smul (k c)) hp).trans ?_)
  have hEach₀ (c : OrderedFinpartition m) : 0 ≤ (C*weight c.length A S)*k c :=
    mul_nonneg (mul_nonneg hC (by unfold weight; positivity)) (hk c)
  calc
    _ ≤ ∑ c : OrderedFinpartition m, ENNReal.ofReal ((C*weight c.length A S)*k c) :=
      Finset.sum_le_sum fun c _ => hEach c
    _ = ENNReal.ofReal (∑ c : OrderedFinpartition m, (C*weight c.length A S)*k c) :=
      (ENNReal.ofReal_sum_of_nonneg fun c _ => hEach₀ c).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (composition_partitionWeights_le m hA hC hD hR hS)

theorem eLpNorm_iteratedFDerivWithin_scaledPhase_le_weight {f : E → F} {g : F → G}
    {s : Set E} {t : Set F} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    (μ : Measure E) (hμ : ∀ᵐ x ∂μ, x ∈ s) {p : ℝ≥0∞} (hp : 1 ≤ p) (spatialWeight : E → ℝ)
    {freq A C D R S : ℝ} (hfreq : 1 ≤ freq)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (L : F →L[ℝ] F) (hL : ‖L‖ ≤ freq) (hMaps : MapsTo (L ∘ f) s t)
    (hF : ∀ n, 0 < n → ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n f s x‖ ≤ D*weight n A R)
    (mG : ∀ n, AEStronglyMeasurable (fun x => spatialWeight x • iteratedFDerivWithin ℝ n g t (L (f x))) μ)
    (hG : ∀ n, eLpNorm (fun x => spatialWeight x • iteratedFDerivWithin ℝ n g t (L (f x))) p μ ≤
      ENNReal.ofReal (C*weight n A S)) (m : ℕ) :
    eLpNorm (fun x => spatialWeight x • iteratedFDerivWithin ℝ m (g ∘ L ∘ f) s x) p μ ≤
      ENNReal.ofReal (freq^m*(C*weight m A (R*(D*S+2)*Real.exp A))) := by
  have hFreqNonneg : 0 ≤ freq := zero_le_one.trans hfreq
  have hF' (n : ℕ) (hn : 0 < n) (x : E) (hx : x ∈ s) :
      ‖iteratedFDerivWithin ℝ n (L ∘ f) s x‖ ≤ (freq*D)*weight n A R := by
    rw [L.iteratedFDerivWithin_comp_left (hf x hx) hs hx
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)]
    calc
      _ ≤ ‖L‖*‖iteratedFDerivWithin ℝ n f s x‖ := L.norm_compContinuousMultilinearMap_le _
      _ ≤ freq*(D*weight n A R) :=
        mul_le_mul hL (hF n hn x hx) (norm_nonneg _) hFreqNonneg
      _ = _ := by ring
  refine (eLpNorm_iteratedFDerivWithin_comp_le_weight hs ht hMaps
    (L.contDiff.comp_contDiffOn hf) hg μ hμ hp spatialWeight hA hC (mul_nonneg hFreqNonneg hD) hR hS hF' mG hG m).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hScale : R*((freq*D)*S+2)*Real.exp A ≤ freq*(R*(D*S+2)*Real.exp A) := by
    have h' : (freq*D)*S+2 ≤ freq*(D*S+2) := by nlinarith only [hfreq]
    calc
      _ ≤ R*(freq*(D*S+2))*Real.exp A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h' hR) (Real.exp_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ C*weight m A (freq*(R*(D*S+2)*Real.exp A)) := by
      have hPow := pow_le_pow_left₀
        (show 0 ≤ R*((freq*D)*S+2)*Real.exp A by positivity) hScale m
      unfold weight
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPow (sq_nonneg _)) (Real.exp_nonneg _)) hC
    _ = _ := by simp only [weight,mul_pow]; ring

end ChaplyginBlowup.DerivativeWeight
