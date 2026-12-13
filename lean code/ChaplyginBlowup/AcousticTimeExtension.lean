import ChaplyginBlowup.SlabWeightedSource
import ChaplyginBlowup.AcousticWeakLocalization

/-! Extension by zero in time preserves both distributional equations in the interior of the original interval. -/
noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

/-- Changing the fields outside the time support of the test functions leaves the integrals in the weak formulation unchanged. -/
theorem WeakBalanceOn.congr_time {I : Set ℝ} {u u' b b' : SpaceTime → ℝ}
    {A A' : SpaceTime → Space} (h : WeakBalanceOn I u A b)
    (hu : EqOn u u' (Prod.fst ⁻¹' I)) (hA : EqOn A A' (Prod.fst ⁻¹' I))
    (hb : EqOn b b' (Prod.fst ⁻¹' I)) : WeakBalanceOn I u' A' b' := by
  intro φ hφ hK hI
  have he : balanceTest u A b φ = balanceTest u' A' b' φ := by
    funext z
    by_cases hz : z ∈ Prod.fst ⁻¹' I
    · simp only [balanceTest, hu hz, hA hz, hb hz]
    · have hs : z ∉ tsupport φ := fun h => hz (hI h)
      have hzφ := image_eq_zero_of_notMem_tsupport hs
      have hd := fderiv_of_notMem_tsupport ℝ hs
      simp [balanceTest, timePartial, spatialGradient, hd, hzφ]
  simpa only [he] using h φ hφ hK hI

/-- The two fields and the two sources extended by zero satisfy the flux equations in the interior of the original time interval. -/
theorem weak_acoustic_extend_time {I J : Set ℝ} (hIJ : I ⊆ J) (U : Variables ℝ)
    {c f G : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hP : WeakBalanceOn I U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) G)
    (hΨ : WeakBalanceOn I U.potential 0 (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z) + f z)) :
    let V := U.extend J
    WeakBalanceOn I V.p (fun z => vectorFlux (c z) (v z) (V.q z) (V.p z)) (extendTime J G) ∧
    WeakBalanceOn I V.potential 0 (fun z =>
      scalarFlux (c z) (v z) (V.q z) (V.p z) + extendTime J f z) := by
  have hJ (z : SpaceTime) (hz : z ∈ Prod.fst ⁻¹' I) : z ∈ Prod.fst ⁻¹' J := hIJ hz
  constructor
  · refine hP.congr_time ?_ ?_ ?_
    · intro z hz
      simp [Variables.extend, extendTime, indicator_of_mem (hJ z hz)]
    · intro z hz
      simp [Variables.extend, extendTime, indicator_of_mem (hJ z hz)]
    · intro z hz
      simp [extendTime, indicator_of_mem (hJ z hz)]
  · refine hΨ.congr_time ?_ (fun _ _ => rfl) ?_
    · intro z hz
      simp [Variables.extend, extendTime, indicator_of_mem (hJ z hz)]
    · intro z hz
      simp [Variables.extend, extendTime, indicator_of_mem (hJ z hz)]

/-- The zero extensions from the closed and open intervals agree almost everywhere in spacetime. -/
theorem extendTime_Icc_ae_eq_Ioo {E : Type*} [Zero E] (a b : ℝ) (u : SpaceTime → E) :
    extendTime (Icc a b) u =ᵐ[volume] extendTime (Ioo a b) u := by
  have ha : ∀ᵐ z : SpaceTime ∂volume, z.1 ≠ a :=
    Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne a)
  have hb : ∀ᵐ z : SpaceTime ∂volume, z.1 ≠ b :=
    Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne b)
  filter_upwards [ha, hb] with z hza hzb
  have hz : z.1 ∈ Icc a b ↔ z.1 ∈ Ioo a b :=
    ⟨fun h => ⟨lt_of_le_of_ne h.1 hza.symm, lt_of_le_of_ne h.2 hzb⟩,
      fun h => Ioo_subset_Icc_self h⟩
  by_cases h : z ∈ Prod.fst ⁻¹' Icc a b
  · have h' : z ∈ Prod.fst ⁻¹' Ioo a b := hz.mp h
    simp only [extendTime, indicator_of_mem h, indicator_of_mem h']
  · have h' : z ∉ Prod.fst ⁻¹' Ioo a b := fun hh => h (hz.mpr hh)
    simp only [extendTime, indicator_of_notMem h, indicator_of_notMem h']

end ChaplyginBlowup.Acoustic
