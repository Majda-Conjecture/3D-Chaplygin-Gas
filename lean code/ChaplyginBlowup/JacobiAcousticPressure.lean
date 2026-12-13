import ChaplyginBlowup.JacobiOrdinaryExistenceKinematics
import ChaplyginBlowup.PressureProjectionIdentification
import ChaplyginBlowup.AcousticMassSourceSplits
import ChaplyginBlowup.SymmetricPhysicalTesting

/-! Once the two force expressions agree, the acoustic source supplies
the actual pressure of the same Jacobi momentum equation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 6300000 in
theorem OrdinaryJacobiSolution.pressure_eq_massSource {T : ℝ}
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
    (Z : OrdinaryJacobiSolution X v ρ b G)
    (hρ : AEMeasurable ρ (slabVolume T)) {a : ℝ} (ha : 0 < a)
    (hLower : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x))
    (hHalf : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2)
    (S : Variables ℝ) (hS : S.Sobolev (timeMeasure T))
    (hSrc : IsMassSource (timeMeasure T) (fun t x => ρ (t,x))
      (ordinaryJacobiPressureForcing v ρ b G Z.velocity) S) :
    Z.pressureGradient =ᵐ[slabMassMeasure T ρ] S.q := by
  let τ := timeMeasure T
  let ν := slabVolume T
  let μ := slabMassMeasure T ρ
  have hPos : ∀ᵐ z ∂ν, 0 < ρ z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Space)))]
      with z hz
    exact ha.trans_le (hLower z.1 hz.1 z.2)
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous _ _
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp_aemeasurable hρ)
    (hPos.mono fun _ hz => (ENNReal.ofReal_pos.mpr hz).ne')
  have hMeas : AEStronglyMeasurable Z.pressureGradient (τ.prod (volume : Measure Space)) := by
    rw [← slabVolume_eq_prod]
    exact Z.pressureGradient_memLp.1.mono_ac hνμ
  suffices h : Z.pressureGradient =ᵐ[τ.prod (volume : Measure Space)] S.q by
    rw [← slabVolume_eq_prod] at h
    exact hμν.ae_le h
  apply ae_eq_of_timeSlices hMeas hS.q_meas
  filter_upwards [Z.pressure_projection,hSrc,ae_timeInterior T] with t ht hu hT
  obtain ⟨hF,hπ,hρt,hEq,_,_⟩ := ht
  obtain ⟨H,g,hM,hH,hq,_⟩ := hu
  obtain ⟨_,hk⟩ := volume_le_massMeasure ha (hLower t hT)
  have hAc := Measure.absolutelyContinuous_of_le_smul hk
  have hFrep : (hF.toLp _ : Space → Space) =ᵐ[volume]
      fun x => ordinaryJacobiPressureForcing v ρ b G Z.velocity (t,x) := hAc.ae_le hF.coeFn_toLp
  have hF₀ : (hF.toLp _ : Space → Space) =ᵐ[volume] H := hFrep.trans hH
  have h := mass_projection_eq_canonical_ae hρt ha (hLower t hT) (hHalf t)
    (hF.toLp _) H hF₀ (potentialOf g) g.val hM
  rw [← hEq] at h
  have hπrep : (hπ.toLp _ : Space → Space) =ᵐ[volume] fun x => Z.pressureGradient (t,x) :=
    hAc.ae_le hπ.coeFn_toLp
  exact hπrep.symm.trans (h.trans hq.symm)

end ChaplyginBlowup.Acoustic
