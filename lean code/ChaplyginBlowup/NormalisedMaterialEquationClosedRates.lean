import ChaplyginBlowup.NormalisedPhysicalTestGraphC1

/-! Read the material derivative of one physical velocity from the same
mass-normalised Bochner graph using only first time rates. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 8000000 in
theorem weak_materialEquation_of_normalisedGraph_closedRates {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContinuousOn X (slabInterior T)) (hv : ContinuousOn v (slabInterior T))
    (hγ : ContinuousOn γ (slabInterior T))
    (hWc : ContinuousOn (lagrangianMass X ρ) (slabInterior T))
    (hODE : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => X (s,a))
      (v (flowLift X (t,a))) (Icc 0 T) (t:ℝ))
    (hRate : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) (Icc 0 T) (t:ℝ))
    (hw : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ (slabInterior T : Set SpaceTime), ρ y ≤ C)
    {r F : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ)) (hF : MemLp F 2 (slabMassMeasure T ρ))
    (w : H1 (E := SpatialL2) T)
    (hwr : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (w : Graph T SpatialL2).fst t x = pullNormalised X ρ r (t,x))
    (hwF : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (w : Graph T SpatialL2).snd t x = pullNormalised X ρ F (t,x))
    (ψ : 𝓓(slabInterior T, Space)) :
    (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y+(γ y/2) • ψ y⟫
      ∂slabMassMeasure T ρ)+(∫ y, ⟪F y,ψ y⟫ ∂slabMassMeasure T ρ) = 0 := by
  let ψd (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y+(γ y/2) • ψ y
  have hSm : MeasurableSet (slabInterior T : Set SpaceTime) := (slabInterior T).isOpen.measurableSet
  have hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) := hWc.aemeasurable hSm
  have hWa : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y := (ae_restrict_mem hSm).mono hw
  obtain ⟨hψ,hψd,p,hp,hpd⟩ :=
    exists_normalisedPhysicalTestGraph_of_closedRates hT hX hv hγ hWc hODE hRate hw hpres hC ψ
  have h := H1_inner_time_parts hT w (H10InH1 T p)
  obtain ⟨h₀,h₁⟩ := H10_trace_endpoints hT p
  simp only [h₀,h₁,inner_zero_right,sub_zero] at h
  have hg₁ : ⟪(w : Graph T SpatialL2).snd,(p : Graph T SpatialL2).fst⟫ =
      ∫ y, ⟪F y,ψ y⟫ ∂slabMassMeasure T ρ :=
    normalised_slices_inner_eq hpres hWm hWa hF hψ hwF hp
  have hg₀ : ⟪(w : Graph T SpatialL2).fst,(p : Graph T SpatialL2).snd⟫ =
      ∫ y, ⟪r y,ψd y⟫ ∂slabMassMeasure T ρ :=
    normalised_slices_inner_eq hpres hWm hWa hr hψd hwr hpd
  change ⟪(w : Graph T SpatialL2).snd,(p : Graph T SpatialL2).fst⟫ +
    ⟪(w : Graph T SpatialL2).fst,(p : Graph T SpatialL2).snd⟫ = 0 at h
  rw [hg₁,hg₀,add_comm] at h
  exact h


end ChaplyginBlowup.Acoustic
