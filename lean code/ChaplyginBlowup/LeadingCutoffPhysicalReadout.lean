import ChaplyginBlowup.LeadingCutoffMeasuredCarleman
import ChaplyginBlowup.OrderedWordClmProductWeight
import ChaplyginBlowup.ProfilePhysicalTransportWeight

/-! Read the physical leading field from the bounded Gram coordinate
using the original frame and the same inverse particle flow. -/

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 19000000 in
theorem leadingCutoff_physicalWordWeight_of_coordinate {X Y : Space → Space}
    (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ 1 X) (hYX : LeftInverse Y X) (hXY : LeftInverse X Y)
    {ℓ ν a R Δ J : ℝ} (hℓ : 0 < ℓ) (hν : 0 < ν) (hν₁ : ν ≤ 1) (ha : 0 ≤ a) (hR : 0 < R)
    (hDisp : ∀ y, ‖X y - y‖ ≤ Δ) (hDet : ∀ y, |(fderiv ℝ X y).det| ≤ J)
    {A rY rQ rU D CQ HU : ℝ} (hA : 0 ≤ A) (hrY : 1 ≤ rY) (hrQ : 0 ≤ rQ) (hrU : 0 ≤ rU)
    (hD : 0 ≤ D) (hCQ : 0 ≤ CQ) (hHU : 0 ≤ HU)
    (hYJet : ∀ m > 0, ∀ x, ‖iteratedFDeriv ℝ m Y x‖ ≤ D * weight m A rY)
    {O : Set Space} (hO : IsOpen O) (hBall : Metric.closedBall 0 (ℓ / 2) ⊆ O)
    (Q : Space → E →L[ℝ] F) (W : Space → E) (q : ℝ)
    (hQ : ContDiffOn ℝ ∞ Q O) (hW : ContDiffOn ℝ ∞ W O) :
    let χ := ManuscriptPacketCutoff.scaledSpatialCutoff ℓ
    let f := ManuscriptPacketAngle.profile ν
    let U (z : Space × ℝ) := (χ z.1 * f z.2) • W z.1
    let μ₂ := transverseWeightedLabelAngleMeasure ℓ a R
    let μTop := transverseLabelAngleMeasure ℓ
    (∀ m (z : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet transverseLabelAngleAxis (Q ∘ Prod.fst) z.val m‖ ≤ CQ * weight m A rQ) →
    (∀ m, let w (z : transverseLabelAngleRegion ℓ) := q • orderedWordJet transverseLabelAngleAxis U z.val m
      MemLp w 2 μ₂ ∧ MemLp w ∞ μTop ∧ lpNorm w 2 μ₂ + lpNorm w ∞ μTop ≤ HU * weight m A rU) →
    let V (z : Space × ℝ) := q • Q (Y z.1) (U (Y z.1, z.2))
    let K := Metric.closedBall (0 : Space) (3 * ℓ / 8)
    let C := (1 + Δ / R)^(2 * a) * J
    let r := 2 * (rY * ((D + 1) * (4 * max rQ rU) + 2) * Real.exp A)
    ContDiff ℝ ∞ V ∧ tsupport V ⊆ (fun z : Space × ℝ => Y z.1) ⁻¹' K ∧
      ∀ m, let j (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis V z m
        MemLp j 2 (profileCylinderMeasure a R) ∧ MemLp j ∞ (profileCylinderMeasure 0 R) ∧
        lpNorm j 2 (profileCylinderMeasure a R) + lpNorm j ∞ (profileCylinderMeasure 0 R) ≤
          (Real.sqrt C + 1) * (3 * CQ * HU) * weight m A r := by
  intro χ f U μ₂ μTop hQJet hUJet V K C r
  let S := O ×ˢ (univ : Set ℝ)
  let P := Q ∘ (Prod.fst : Space × ℝ → Space)
  let v (z : Space × ℝ) := P z (U z)
  let u (z : Space × ℝ) := q • v z
  have hS : IsOpen S := hO.prod isOpen_univ
  have hK : IsClosed K := Metric.isClosed_closedBall
  have hKB : K ⊆ Metric.closedBall 0 (ℓ / 2) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hKS : K ×ˢ (univ : Set ℝ) ⊆ S := fun z hz => ⟨hBall (hKB hz.1), hz.2⟩
  have hRegion : transverseLabelAngleRegion ℓ ⊆ S := fun z hz => ⟨hBall hz.1, mem_univ _⟩
  have hχ := (ManuscriptPacketCutoff.scaledSpatialCutoff_properties hℓ).1
  have hf := ManuscriptPacketAngle.profile_smooth hν hν₁
  have hP : ContDiffOn ℝ ∞ P S := hQ.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hU : ContDiffOn ℝ ∞ U S :=
    ((hχ.comp contDiff_fst).mul (hf.comp contDiff_snd)).contDiffOn.smul
      (hW.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
  have hv : ContDiffOn ℝ ∞ v S := hP.clm_apply hU
  have hu : ContDiffOn ℝ ∞ u S := hv.const_smul q
  have hZero (z : Space × ℝ) (hz : z.1 ∉ K) : u z = 0 := by
    have hχ₀ : χ z.1 = 0 := Function.notMem_support.mp fun h =>
      hz ((ManuscriptPacketCutoff.scaledSpatialCutoff_properties hℓ).2.2.2 (subset_tsupport χ h))
    simp [u, v, U, hχ₀]
  have hEq : S.indicator u ∘ Prod.map Y (id : ℝ → ℝ) = V := by
    funext z
    by_cases hz : (Y z.1, z.2) ∈ S
    · exact indicator_of_mem hz _
    · have hy : Y z.1 ∉ K := fun hy => hz (hKS ⟨hy, mem_univ _⟩)
      exact (indicator_of_notMem hz _).trans (hZero (Y z.1, z.2) hy).symm
  have hP₀ (z : transverseLabelAngleRegion ℓ) : ‖P z.val‖ ≤ CQ := by
    have he : ‖orderedWordJet transverseLabelAngleAxis P z.val 0‖ = ‖P z.val‖ := by
      simp [orderedWordJet, orderedDerivative, PiLp.norm_eq_of_L2]
    have hz := hQJet 0 z
    change ‖orderedWordJet transverseLabelAngleAxis P z.val 0‖ ≤ CQ * weight 0 A rQ at hz
    rw [he] at hz
    simpa [weight] using hz
  let s := max rQ rU
  let H := 3 * CQ * HU
  have hs : 0 ≤ s := hrQ.trans (le_max_left _ _)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hJet (m : ℕ) (z : transverseLabelAngleRegion ℓ) :
      orderedWordJet transverseLabelAngleAxis u z.val m = q • orderedWordJet transverseLabelAngleAxis v z.val m := by
    apply PiLp.ext
    intro j
    exact orderedDerivative_map hS (List.ofFn (transverseLabelAngleAxis ∘ j))
      (q • ContinuousLinearMap.id ℝ F) hv (hRegion z.property)
  have hCont (m : ℕ) : Continuous (fun z : transverseLabelAngleRegion ℓ =>
      q • orderedWordJet transverseLabelAngleAxis v z.val m) := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → Fin 4 => F)).symm
    have h : ContinuousOn (fun x => orderedWordJet transverseLabelAngleAxis v x m) S := by
      refine L.continuous.comp_continuousOn (continuousOn_pi.mpr fun j => ?_)
      exact (orderedDerivative_contDiffOn hS (List.ofFn (transverseLabelAngleAxis ∘ j)) hv).continuousOn
    exact (h.comp_continuous continuous_subtype_val (fun z => hRegion z.property)).const_smul q
  let j (m : ℕ) (z : transverseLabelAngleRegion ℓ) := orderedWordJet transverseLabelAngleAxis u z.val m
  have hTwo (m : ℕ) : MemLp (j m) 2 μ₂ ∧ lpNorm (j m) 2 μ₂ ≤ H * weight m A s := by
    simp only [j, hJet]
    exact memLp_and_lpNorm_smul_orderedWordJet_clm_apply_le_weight (ν := μ₂) (p := 2) (by norm_num)
      hS Subtype.val (fun z => hRegion z.property) transverseLabelAngleAxis P U q hP hU
      hA hCQ hHU hrQ hrU hP₀ (fun n _ z => hQJet n z)
      (fun n => ⟨(hUJet n).1, (le_add_of_nonneg_right lpNorm_nonneg).trans (hUJet n).2.2⟩)
      m (hCont m).aestronglyMeasurable
  have hTop (m : ℕ) : MemLp (j m) ∞ (transverseWeightedLabelAngleMeasure ℓ 0 R) ∧
      lpNorm (j m) ∞ (transverseWeightedLabelAngleMeasure ℓ 0 R) ≤ H * weight m A s := by
    simp only [j, hJet, transverseWeightedLabelAngleMeasure_zero_weight]
    exact memLp_and_lpNorm_smul_orderedWordJet_clm_apply_le_weight (ν := μTop) (p := ∞) le_top
      hS Subtype.val (fun z => hRegion z.property) transverseLabelAngleAxis P U q hP hU
      hA hCQ hHU hrQ hrU hP₀ (fun n _ z => hQJet n z)
      (fun n => ⟨(hUJet n).2.1, (le_add_of_nonneg_left lpNorm_nonneg).trans (hUJet n).2.2⟩)
      m (hCont m).aestronglyMeasurable
  obtain ⟨hV, _, hSup, hV₂⟩ := physicalProfile_of_inverseFlow_zeroExtension_le_weight hY hX hYX hXY
    ha hR hDisp hDet hA hrY hs hD hH hYJet hS hK hKB hKS hRegion u hu
    (fun z _ => hZero z) (p := 2) (by norm_num) hTwo
  have hVTop := (physicalProfile_of_inverseFlow_zeroExtension_le_weight hY hX hYX hXY
    (a := 0) le_rfl hR hDisp hDet hA hrY hs hD hH hYJet hS hK hKB hKS hRegion u hu
    (fun z _ => hZero z) (p := ∞) le_top hTop).2.2.2
  rw [hEq] at hV hSup hV₂ hVTop
  refine ⟨hV, hSup, fun m => ⟨(hV₂ m).1, (hVTop m).1, ?_⟩⟩
  have hExpo : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num [ENNReal.toReal_div]
  have h₂ : lpNorm (fun z => orderedWordJet transverseLabelAngleAxis V z m) 2
      (profileCylinderMeasure a R) ≤ Real.sqrt C * H * weight m A r := by
    simpa only [hExpo, ← Real.sqrt_eq_rpow, C, H, r, s] using (hV₂ m).2
  have hTopNorm : lpNorm (fun z => orderedWordJet transverseLabelAngleAxis V z m) ∞
      (profileCylinderMeasure 0 R) ≤ H * weight m A r := by
    simpa only [one_div, ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, one_mul, H, r, s] using (hVTop m).2
  exact (add_le_add h₂ hTopNorm).trans_eq (by dsimp only [H]; ring)

end ChaplyginBlowup.Ray
