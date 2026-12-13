import ChaplyginBlowup.JacobiLabelExistence
import ChaplyginBlowup.JacobiSlabKinematics
import ChaplyginBlowup.NormalisedMaterialEquation
import ChaplyginBlowup.TimeInnerParts

/-! The two-source regularity estimate acts on the same Jacobi displacement.
The differentiated source is moved to the actual zero-endpoint test graph. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 4200000 in
theorem jacobiLabelSources_eq_of_material_split {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (m : MassSpatialFamily T X v ρ) (M Γ : SlabEndomorphism T)
    (hM : ∀ u : TimeL2 T SpatialL2, (M u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.normalise t (u t))
    (hΓ : ∀ u : TimeL2 T SpatialL2, (Γ u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.halfResidual t (u t))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ u : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L u t a = pullNormalised X ρ u (t,a))
    (G G₀ G₁ DG₁ : MassSlabL2 T ρ) (hG : G = G₀+DG₁)
    (hDG₁ : WithLp.toLp 2 (L G₁,L DG₁+Γ (L G₁)) ∈ H1 (E := SpatialL2) T)
    (w : Graph T SpatialL2) (hw : w ∈ H10 (E := SpatialL2) T) :
    jacobiLabelSources X ρ G 0 w = jacobiLabelSources X ρ G₀ G₁ w := by
  have hM' (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        M u t a = massScaleLabelPath X ρ u t a := by
    filter_upwards [hM u,ae_restrict_mem measurableSet_Ioc] with t ht hTime
    rw [ht]
    filter_upwards [m.normalise_ae t (Ioc_subset_Icc_self hTime) (u t)] with a ha
    rw [ha]
    simp only [massScaleLabelPath,massNormalisationCoefficient,smul_apply,one_apply_eq_self]
  have hΓ' := actsAsSlabCoefficient_of_timeAction hΓ m.halfResidual_ae
  have hSym := halfMassResidual_slab_adjoint hΓ'
  have hParts₀ := massNormalisedGraph_mem_H10 hT m M Γ hM hΓ hw
  let W : H10 (E := SpatialL2) T := ⟨WithLp.toLp 2 (M w.fst,M w.snd-Γ (M w.fst)),hParts₀⟩
  let U : H1 (E := SpatialL2) T := ⟨WithLp.toLp 2 (L G₁,L DG₁+Γ (L G₁)),hDG₁⟩
  have hParts := H1_inner_time_parts hT U (H10InH1 T W)
  obtain ⟨hL₀,hR₀⟩ := H10_trace_endpoints hT W
  simp only [hL₀,hR₀,inner_zero_right,sub_zero] at hParts
  change ⟪L DG₁+Γ (L G₁),M w.fst⟫ + ⟪L G₁,M w.snd-Γ (M w.fst)⟫ = 0 at hParts
  have hΓip :
      ⟪L G₁,Γ (M w.fst)⟫ = ⟪Γ (L G₁),M w.fst⟫ := by
    rw [← adjoint_inner_left Γ (M w.fst) (L G₁),hSym]
  rw [inner_add_left,inner_sub_right,hΓip] at hParts
  have hOrd (g : MassSlabL2 T ρ) :
      jacobiLabelSources X ρ g 0 w = -⟪L g,M w.fst⟫ := by
    have hp := labelPairing_eq_inner (hL g) (hM' w.fst)
    change labelPairing T (fun t a => pullNormalised X ρ g (t,a))
      (massScaleLabelPath X ρ w.fst) = _ at hp
    change -labelPairing T (fun t a => pullNormalised X ρ g (t,a))
      (massScaleLabelPath X ρ w.fst)+
      labelPairing T (fun t a => pullNormalised X ρ (0 : SpaceTime → Space) (t,a))
        (massScaleLabelPath X ρ w.snd) = _
    rw [hp]
    simp [labelPairing,pullNormalised]
  have hSrc : jacobiLabelSources X ρ G₀ G₁ w =
      -⟪L G₀,M w.fst⟫+⟪L G₁,M w.snd⟫ := by
    exact congrArg₂ (fun x y : ℝ => -x+y) (labelPairing_eq_inner (hL G₀) (hM' w.fst))
      (labelPairing_eq_inner (hL G₁) (hM' w.snd))
  rw [hOrd G,hG,map_add,inner_add_left,hSrc]
  linarith only [hParts]

theorem solvesJacobiLabel_of_material_split {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (m : MassSpatialFamily T X v ρ) (M Γ : SlabEndomorphism T)
    (hM : ∀ u : TimeL2 T SpatialL2, (M u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.normalise t (u t))
    (hΓ : ∀ u : TimeL2 T SpatialL2, (Γ u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.halfResidual t (u t))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ u : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L u t a = pullNormalised X ρ u (t,a))
    {G G₀ G₁ DG₁ : MassSlabL2 T ρ} (hG : G = G₀+DG₁)
    (hDG₁ : WithLp.toLp 2 (L G₁,L DG₁+Γ (L G₁)) ∈ H1 (E := SpatialL2) T)
    {z : Graph T SpatialL2} (hz : solvesJacobiLabel X v ρ b G 0 z) :
    solvesJacobiLabel X v ρ b G₀ G₁ z := by
  refine ⟨hz.1,fun w hw => (hz.2 w hw).trans ?_⟩
  exact jacobiLabelSources_eq_of_material_split hT m M Γ hM hΓ L hL G G₀ G₁ DG₁ hG
    hDG₁ w hw.1

end ChaplyginBlowup.Acoustic
