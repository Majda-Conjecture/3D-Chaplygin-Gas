import ChaplyginBlowup.JacobiAcousticPressure
import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.CoupledForceContraction

/-! At the fixed force, the actual Jacobi momentum uses the same pressure
source as the original acoustic equations. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 7200000 in
theorem coupledMomentum_of_fixedForce {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {c f : SpaceTime → ℝ} {a : ℝ} (ha : 0 < a) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let τ := timeMeasure T
    let μ := slabMassMeasure T ρ
    (∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x)) →
    AEMeasurable ρ (slabVolume T) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    ∀ (F G : MassSlabL2 T ρ) (J : OrdinaryJacobiSolution X v ρ 0 G)
      (S : AcousticDriveSolution T hT c v f (ordinaryJacobiPressureForcing v ρ 0 F J.velocity)),
      (G : SpaceTime → Space) =ᵐ[μ] (fun z => F z-velocitySkew v z (S.state.q z)) →
      IsOrdinaryJacobiMomentum (T := T) v ρ 0
        (fun z => F z-velocitySkew v z (S.state.q z)) J.velocity S.source.q := by
  intro ρ τ μ hLower hρ hSmall F G J S hGae
  have hρpos : ∀ᵐ z ∂slabVolume T, 0 < ρ z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Space)))]
      with z hz
    exact ha.trans_le (hLower z.1 hz.1 z.2)
  have hAc : slabVolume T ≪ μ :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp_aemeasurable hρ)
      (hρpos.mono fun _ hz => (ENNReal.ofReal_pos.mpr hz).ne')
  have hGa := hAc.ae_le hGae
  rw [slabVolume_eq_prod] at hGa
  have hS : IsMassSource τ (fun t x => ρ (t,x))
      (ordinaryJacobiPressureForcing v ρ 0 G J.velocity) S.source := by
    apply S.vector_source.congr_raw
    filter_upwards [hGa] with z hz
    simp only [ordinaryJacobiPressureForcing,hz]
    abel
  have hπ := J.pressure_eq_massSource hρ ha hLower hSmall S.source S.source_sobolev hS
  intro φ
  have hMom := J.momentum_equation φ
  refine hMom.trans (integral_congr_ae ?_)
  filter_upwards [hπ,hGae] with z hπz hGz
  rw [hπz,hGz]

set_option maxHeartbeats 7200000 in
theorem coupledMomentum_of_forceContraction {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {c f : SpaceTime → ℝ}
    {a : ℝ} (ha : 0 < a) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let τ := timeMeasure T
    let μ := slabMassMeasure T ρ
    (∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x)) →
    AEMeasurable ρ (slabVolume T) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    ∀ (F : MassSlabL2 T ρ) (J : (G : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ 0 G)
      (S : (G : MassSlabL2 T ρ) → AcousticDriveSolution T hT c v f
        (ordinaryJacobiPressureForcing v ρ 0 F (J G).velocity))
      (P : MassSlabL2 T ρ → MassSlabL2 T ρ),
      (∀ G, (P G : SpaceTime → Space) =ᵐ[μ] fun z => -(velocitySkew v z ((S G).state.q z))) →
      (∀ G H, ‖(F+P G)-(F+P H)‖ ≤ (1/2:ℝ)*‖G-H‖) →
      ∃ G : MassSlabL2 T ρ, G = F+P G ∧ ‖G‖ ≤ 2*‖F+P 0‖ ∧
        IsOrdinaryJacobiMomentum (T := T) v ρ 0
          (fun z => F z-velocitySkew v z ((S G).state.q z))
          (J G).velocity (S G).source.q := by
  intro ρ τ μ hLower hρ hSmall F J S P hP hStep
  obtain ⟨G,hG,hBound,_⟩ := exists_fixedCoupledForce (fun H => F+P H) hStep
  have hGae : (G : SpaceTime → Space) =ᵐ[μ] fun z =>
      F z-velocitySkew v z ((S G).state.q z) := by
    filter_upwards [Lp.coeFn_add F (P G),hP G] with z h₁ h₂
    change (F+P G) z = F z+P G z at h₁
    have he : G z = F z+P G z := (congrArg (fun V : MassSlabL2 T ρ => V z) hG.symm).trans h₁
    rw [he,h₂,sub_eq_add_neg]
  exact ⟨G,hG.symm,hBound,
    coupledMomentum_of_fixedForce hT ha hLower hρ hSmall F G (J G) (S G) hGae⟩

end ChaplyginBlowup.Acoustic
