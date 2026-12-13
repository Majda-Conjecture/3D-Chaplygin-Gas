import ChaplyginBlowup.AcousticSpatialFluxPair
import ChaplyginBlowup.AcousticSpatialCutCoefficient

/-! The actual acoustic flux coefficients are C¹ on the closed physical
slab. No off-slab continuation of the background is needed for the
pure spatial derivative commutator. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "Fibre" => WithLp 2 (ℝ × Space)

/-- The original paired acoustic flux map is differentiable on the same
coefficient region using the actual sound speed and velocity. -/
theorem acousticFluxPairMap_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ∞ω} {c : X → ℝ} {v : X → Space} {S : Set X} (hc : ContDiffOn ℝ k c S) (hn : ∀ z ∈ S, c z ≠ 0) (hv : ContDiffOn ℝ k v S) :
    ContDiffOn ℝ k (fun z => acousticFluxPairMap (c z) (v z)) S := by
  let P : (((ℝ × Space) →L[ℝ] ℝ) × ((ℝ × Space) →L[ℝ] Space)) ≃L[ℝ]
      ((ℝ × Space) →L[ℝ] (ℝ × Space)) := ContinuousLinearMap.prodL ℝ
  have hV : ContDiffOn ℝ k (fun z => vectorFluxMap (c z) (v z)) S :=
    ((hc.inv hn).smul contDiffOn_const).sub (contDiffOn_const.smulRight hv)
  have hC : ContDiffOn ℝ k (fun z => scalarFluxMap (c z) (v z)) S :=
    ((hc.pow 3).smul contDiffOn_const).sub
      (((innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hv).clm_comp contDiffOn_const)
  have hP : ContDiffOn ℝ k (fun z => (scalarFluxMap (c z) (v z)).prod (vectorFluxMap (c z) (v z))) S :=
    P.toContinuousLinearMap.contDiff.comp_contDiffOn (hC.prodMk hV)
  exact (contDiffOn_const (c := energyPairMap)).clm_comp
    (hP.clm_comp (contDiffOn_const (c := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toContinuousLinearMap)))

set_option maxHeartbeats 1800000 in
/-- The actual spatial derivative of the original compactly localized
flux coefficient is continuous through both time endpoints. -/
theorem closedSlab_spatialDerivative_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {A : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ 1 A S →
    (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun x => A (t,x))) ∧
    ContinuousOn (fun z : SpaceTime => fderiv ℝ (fun x => A (z.1,x)) z.2) S := by
  intro S hA
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨fun t ht => contDiffOn_univ.mp (hA.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht,trivial⟩)),?_⟩
  have hD : ContinuousOn (fun z => (fderivWithin ℝ A S z).comp (inr ℝ ℝ Space)) S :=
    (hA.continuousOn_fderivWithin hs (by simp)).clm_comp continuousOn_const
  apply hD.congr
  rintro ⟨t,x⟩ ht
  have hF := (hA.differentiableOn (by simp) (t,x) ht).hasFDerivWithinAt
  have hX := (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).hasFDerivWithinAt (s := (univ : Set Space))
  exact (hasFDerivWithinAt_univ.mp (hF.comp x hX (fun _ _ => ⟨ht.1,trivial⟩))).fderiv

end ChaplyginBlowup.Acoustic
