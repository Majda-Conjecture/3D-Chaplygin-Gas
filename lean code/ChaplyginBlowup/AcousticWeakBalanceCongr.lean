import ChaplyginBlowup.SymmetricPhysicalTesting
import ChaplyginBlowup.AcousticWeakLocalization

/-! Changing representatives on a null set preserves the two actual
acoustic distributional equations on the open time slab. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 2900000 in
theorem WeakBalanceOn.congr_slab {T : ℝ}
    {p p' b b' : SpaceTime → ℝ} {A A' : SpaceTime → Space}
    (h : WeakBalanceOn (Ioo 0 T) p A b)
    (hp : p =ᵐ[(timeMeasure T).prod volume] p')
    (hA : A =ᵐ[(timeMeasure T).prod volume] A')
    (hb : b =ᵐ[(timeMeasure T).prod volume] b') :
    WeakBalanceOn (Ioo 0 T) p' A' b' := by
  intro φ hφ hK hS
  let g := balanceTest p A b φ
  let g' := balanceTest p' A' b' φ
  let S : Set SpaceTime := Prod.fst ⁻¹' Ioc 0 T
  have hZero (z : SpaceTime) (hz : z ∉ S) : φ z = 0 ∧ timePartial φ z = 0 ∧ spatialGradient φ z = 0 := by
    have hn : z ∉ tsupport φ := fun h => hz ⟨(hS h).1,(hS h).2.le⟩
    refine ⟨Function.notMem_support.mp (fun h => hn (subset_tsupport _ h)),?_,?_⟩
    · simp [timePartial,fderiv_of_notMem_tsupport ℝ hn]
    · simp [spatialGradient,fderiv_of_notMem_tsupport ℝ hn]
  have hZ (z : SpaceTime) (hz : z ∉ S) : g z = 0 ∧ g' z = 0 := by
    obtain ⟨h₀,h₁,h₂⟩ := hZero z hz
    simp [g,g',balanceTest,h₀,h₁,h₂]
  have hEq : g =ᵐ[(timeMeasure T).prod volume] g' := by
    filter_upwards [hp,hA,hb] with z hp' hA' hb'
    simp only [g,g',balanceTest,hp',hA',hb']
  obtain ⟨hI,hG⟩ := h φ hφ hK hS
  have hSlab : ((timeMeasure T).prod (volume : Measure Space)) = (volume : Measure SpaceTime).restrict S :=
    timeSlab_prod_eq_restrict T
  have hi : Integrable g ((timeMeasure T).prod volume) := by
    rw [hSlab]
    exact hI.integrableOn
  have hInt : ∫ z, g z ∂((timeMeasure T).prod volume) = 0 := by
    have hMeas : MeasurableSet S := measurableSet_Ioc.preimage measurable_fst
    have he : S.indicator g = g := by
      funext z
      by_cases hz : z ∈ S
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz,(hZ z hz).1]
    rw [hSlab,← integral_indicator hMeas,he]
    exact hG
  exact integral_zero_of_supported_slab (fun z hz => (hZ z hz).2) (hi.congr hEq)
    ((integral_congr_ae hEq.symm).trans hInt)

end ChaplyginBlowup.Acoustic
