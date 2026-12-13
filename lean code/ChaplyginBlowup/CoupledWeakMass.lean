import ChaplyginBlowup.MollifiedWeakGradient
import ChaplyginBlowup.PhysicalSolenoidalVelocity
import ChaplyginBlowup.SlabMassCompactSupport
import ChaplyginBlowup.AcousticWeakLocalization

/-! Reinsert the mass-solenoidal Jacobi velocity into the distributional
density equation on the actual spacetime slab. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private theorem tsupport_spatialGradient_subset (φ : SpaceTime → ℝ) :
    tsupport (spatialGradient φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (by simp [spatialGradient,fderiv_of_notMem_tsupport ℝ hn])

set_option maxHeartbeats 6500000 in
theorem IsMassSolenoidal.spacetime_test {T : ℝ} {ρ : SpaceTime → ℝ} {u : SpaceTime → Space}
    (hu : IsMassSolenoidal (T := T) ρ u)
    (hU : MemLp u 2 (slabMassMeasure T ρ)) (hρm : Measurable ρ)
    {a : ℝ} (hρ : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ ρ (t,x) ∧ ρ (t,x) ≤ a)
    {φ : SpaceTime → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hK : HasCompactSupport φ) (hSlab : tsupport φ ⊆ Prod.fst ⁻¹' Ioo 0 T) :
    let G (z : SpaceTime) := ⟪ρ z • u z,spatialGradient φ z⟫
    Integrable G volume ∧ (∫ z, G z) = 0 := by
  intro G
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hmS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hGrad := tsupport_spatialGradient_subset φ
  have hK' : HasCompactSupport (spatialGradient φ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hGrad
  have hΦ : MemLp (spatialGradient φ) 2 (slabMassMeasure T ρ) :=
    memLp_slabMass_of_compactSupport (fun z hz => (hρ z.1 hz.1 z.2).2)
      (smooth_spatialGradient hφ).continuous hK'
  let L (z : SpaceTime) := ⟪u z,spatialGradient φ z⟫
  have hL : Integrable L (slabMassMeasure T ρ) := integrable_inner_of_memLp hU hΦ
  have hf (μ : Measure SpaceTime) : AEMeasurable (ENNReal.ofReal ∘ ρ) μ :=
    (ENNReal.measurable_ofReal.comp hρm).aemeasurable
  have hFin (μ : Measure SpaceTime) : ∀ᵐ z ∂μ, (ENNReal.ofReal ∘ ρ) z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hP : Integrable (fun z => ((ENNReal.ofReal ∘ ρ) z).toReal • L z) (slabVolume T) :=
    (integrable_withDensity_iff_integrable_smul₀' (hf _) (hFin _)).mp hL
  have hG : Integrable G (slabVolume T) := hP.congr (by
    filter_upwards [ae_restrict_mem hmS] with z hz
    simp only [Function.comp_apply,ENNReal.toReal_ofReal (hρ z.1 hz.1 z.2).1,
      smul_eq_mul,L,G,real_inner_smul_left])
  have hInt := hG
  rw [slabVolume_eq_prod] at hInt
  have hZero : (∫ z, G z ∂slabVolume T) = 0 := by
    rw [slabVolume_eq_prod,integral_prod G hInt]
    apply integral_eq_zero_of_ae
    filter_upwards [hu,ae_timeInterior T] with t ht htT
    let ψ : ScalarTest := ⟨fun x => φ (t,x),hφ.comp (contDiff_const.prodMk contDiff_id),
      compact_space_slice hK t,fun _ _ => trivial⟩
    have hg (x : Space) : spatialGradient φ (t,x) = gradient ψ x :=
      spatialGradient_slice (hφ.differentiable (by simp) (t,x))
    have hMeas : Measurable (ENNReal.ofReal ∘ fun x : Space => ρ (t,x)) :=
      ENNReal.measurable_ofReal.comp (hρm.comp (measurable_const.prodMk measurable_id))
    have hEq := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure Space)) hMeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (fun x : Space => ⟪u (t,x),gradient ψ x⟫)
    have hS := ht ψ
    change (∫ x, ⟪u (t,x),gradient ψ x⟫ ∂(volume : Measure Space).withDensity
      (ENNReal.ofReal ∘ fun y : Space => ρ (t,y))) = 0 at hS
    rw [hEq] at hS
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hS
    simp only [G,hg,real_inner_smul_left,Function.comp_apply,
      ENNReal.toReal_ofReal (hρ t htT x).1,smul_eq_mul]
  have hOutside : ∀ z ∉ S, G z = 0 := by
    intro z hz
    have hx : z ∉ tsupport (spatialGradient φ) := fun h =>
      hz ⟨hSlab (hGrad h),mem_univ _⟩
    have hx' : spatialGradient φ z = 0 := Function.notMem_support.mp
      (fun h => hx (subset_tsupport _ h))
    simp only [G,hx',inner_zero_right]
  have hInd : S.indicator G = G := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz,hOutside z hz]
  change IntegrableOn G S volume at hG
  change (∫ z in S, G z) = 0 at hZero
  rw [← integrable_indicator_iff hmS,hInd] at hG
  rw [← integral_indicator hmS,hInd] at hZero
  exact ⟨hG,hZero⟩

set_option maxHeartbeats 3900000 in
theorem weakMassBalance_add_solenoidal {T : ℝ} {c : SpaceTime → ℝ} {v u : SpaceTime → Space}
    (U : Variables ℝ) (b : SpaceTime → ℝ)
    (hP : WeakBalanceOn (Ioo 0 T) U.p
      (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) b)
    (hu : IsMassSolenoidal (T := T) (fun z => (c z)⁻¹) u)
    (hU : MemLp u 2 (slabMassMeasure T (fun z => (c z)⁻¹))) (hc : Measurable c)
    {a : ℝ} (hρ : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ (c (t,x))⁻¹ ∧ (c (t,x))⁻¹ ≤ a) :
    WeakBalanceOn (Ioo 0 T) U.p
      (fun z => vectorFlux (c z) (v z) (u z+U.q z) (U.p z)) b := by
  intro φ hφ hK hSlab
  obtain ⟨hTest,hZero⟩ := hP φ hφ hK hSlab
  obtain ⟨hAdd,hAddZero⟩ := hu.spacetime_test hU hc.inv hρ hφ hK hSlab
  let A (z : SpaceTime) := vectorFlux (c z) (v z) (U.q z) (U.p z)
  let G (z : SpaceTime) := ⟪(c z)⁻¹ • u z,spatialGradient φ z⟫
  have he : balanceTest U.p (fun z => vectorFlux (c z) (v z) (u z+U.q z) (U.p z)) b φ =
      fun z => balanceTest U.p A b φ z-G z := by
    funext z
    simp only [balanceTest,vectorFlux,A,G,smul_add,inner_add_left,inner_sub_left]
    ring
  rw [he]
  exact ⟨hTest.sub hAdd,by rw [integral_sub hTest hAdd,hZero,hAddZero,sub_zero]⟩

end ChaplyginBlowup.Acoustic
