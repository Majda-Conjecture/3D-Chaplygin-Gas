import ChaplyginBlowup.NormalisedMaterialEquation
import ChaplyginBlowup.SlabL2Slices

/-! Returning from the Bochner label graph to actual physical mass fields. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- A Bochner label value yields a genuine Eulerian mass-field representative,
with exactly the original norm. -/
theorem exists_physical_of_bochnerLabel {T : ℝ} {X Y : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hY : Measurable Y)
    (hInv : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (g : TimeL2 T SpatialL2) :
    ∃ r : SpaceTime → Space, MemLp r 2 (slabMassMeasure T ρ) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), g t a = pullNormalised X ρ r (t,a)) ∧
      ‖g‖ = Real.sqrt (∫ y, ‖r y‖ ^ 2 ∂slabMassMeasure T ρ) := by
  let L := slabL2Slices T
  let f := L.symm g
  have hf : MemLp (f : SpaceTime → Space) 2 (slabVolume T) :=
    (slabVolume_eq_prod T).symm ▸ Lp.memLp f
  obtain ⟨r,hr,hPull,hNorm⟩ := exists_physical_of_normalisedLabel hX hY hInv hwm hwp hf
  have he : L f = g := L.apply_symm_apply g
  have hF := slabL2Slices_ae f
  change ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), L f t a = f (t,a) at hF
  rw [he] at hF
  have ha : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      pullNormalised X ρ r (t,a) = f (t,a) := by
    rw [slabVolume_eq_prod] at hPull
    exact Measure.ae_ae_of_ae_prod hPull
  refine ⟨r,hr,?_,?_⟩
  · filter_upwards [hF,ha] with t ht ht'
    filter_upwards [ht,ht'] with a hs hs'
    exact hs.trans hs'.symm
  · have hsq : ∫ z, ‖f z‖ ^ 2 ∂slabVolume T = ‖f‖ ^ 2 := by
      rw [slabVolume_eq_prod, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [hNorm, hsq, Real.sqrt_sq (norm_nonneg _), L.symm.norm_map]

set_option maxHeartbeats 3800000 in
/-- From the actual label graph recover a physical velocity, its weak
material derivative with the half residual, and both physical norms. -/
theorem exists_physical_of_normalisedGraph {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hY : Measurable Y) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hγ : ContDiffOn ℝ ∞ γ U)
    (hInv : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ y ≤ C) (w : H1 (E := SpatialL2) T) :
    ∃ r F : SpaceTime → Space, MemLp r 2 (slabMassMeasure T ρ) ∧ MemLp F 2 (slabMassMeasure T ρ) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        (w : Graph T SpatialL2).fst t a = pullNormalised X ρ r (t,a) ∧
        (w : Graph T SpatialL2).snd t a = pullNormalised X ρ F (t,a)) ∧
      (‖(w : Graph T SpatialL2).fst‖ = Real.sqrt (∫ y, ‖r y‖ ^ 2 ∂slabMassMeasure T ρ)) ∧
      (‖(w : Graph T SpatialL2).snd‖ = Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂slabMassMeasure T ρ)) ∧
      ∀ ψ : 𝓓(slabInterior T, Space),
        (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y⟫
          ∂slabMassMeasure T ρ) + (∫ y, ⟪F y,ψ y⟫ ∂slabMassMeasure T ρ) = 0 := by
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set Space)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O := fun y hy => hSlab ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn hO hX hρ.continuousOn hmap).mono hOs).aemeasurable hSm
  have hwp : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y :=
    (ae_restrict_mem hSm).mono fun y hy => hw y (hOs hy)
  obtain ⟨r,hr,hwr,hnr⟩ := exists_physical_of_bochnerLabel hpres hY hInv hwm hwp (w : Graph T SpatialL2).fst
  obtain ⟨F,hF,hwF,hnF⟩ := exists_physical_of_bochnerLabel hpres hY hInv hwm hwp (w : Graph T SpatialL2).snd
  refine ⟨r,F,hr,hF,?_,hnr,hnF,?_⟩
  · filter_upwards [hwr,hwF] with t ht ht'
    filter_upwards [ht,ht'] with a ha ha'
    exact ⟨ha,ha'⟩
  · exact weak_materialEquation_of_normalisedGraph hT hO hU hX hv hρ hγ hmap hflow hMass hSlab hUs hw
      hpres hC hr hF w hwr hwF

end ChaplyginBlowup.Acoustic
