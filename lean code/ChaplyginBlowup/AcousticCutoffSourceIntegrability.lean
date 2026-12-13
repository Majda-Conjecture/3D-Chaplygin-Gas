import ChaplyginBlowup.AcousticCutoffDerivativeWork
import ChaplyginBlowup.AcousticWeakCutMixedSources

/-! The actual ordinary and annular rates in the weak cutoff system are
jointly integrable. The derivative terms remain on the original cutoff. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newtonian Helmholtz

set_option maxHeartbeats 3300000 in
/-- Joint integrability of all actual cutoff terms of the original split
on one closed slab. The ordinary pressure term retains the derivative of
the inverse-sound speed times the cutoff gradient. -/
theorem integrable_actual_cutoff_sources {T : ℝ} (hT : 0 < T)
    {c G H f g : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    {U : Variables ℝ} (hp : LocallyIntegrable U.p ((timeMeasure T).prod volume))
    (hψ : LocallyIntegrable U.potential ((timeMeasure T).prod volume))
    (hq : LocallyIntegrable U.q ((timeMeasure T).prod volume))
    (hG : LocallyIntegrable G ((timeMeasure T).prod volume))
    (hH : LocallyIntegrable H ((timeMeasure T).prod volume))
    (hf : LocallyIntegrable f ((timeMeasure T).prod volume))
    (hg : LocallyIntegrable g ((timeMeasure T).prod volume))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    Integrable (fun z => χ z.2*(G+H) z-⟪gradient χ z.2,vectorFlux (c z) (v z) (U.q z) (U.p z)⟫) μ ∧
    Integrable (cutPressureSourceOfWeakGradient χ c U G v) μ ∧ Integrable (cutField χ H) μ ∧
    Integrable (cutPotentialSource χ U.potential f v) μ ∧ Integrable (cutField χ g) μ := by
  intro μ
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let K := tsupport χ
  let X (z : SpaceTime) := gradient χ z.2
  let V (z : SpaceTime) := ⟪v z,X z⟫
  let A (i : Fin 3) (z : SpaceTime) := -((c z)⁻¹*X z i)
  have hInv := hc.inv (fun z hz => hn z.1 hz.1 z.2)
  have hχc : Continuous (fun z : SpaceTime => χ z.2) := hχ.continuous.comp continuous_snd
  have hX : ContDiff ℝ 1 X := ((smooth_gradient hχ).of_le (by simp)).comp contDiff_snd
  have hV : ContinuousOn V S := hv.inner hX.continuous.continuousOn
  have hs (x : Space) (hx : x ∉ K) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hsX (x : Space) (hx : x ∉ K) : gradient χ x = 0 := by
    rw [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]
  have hsV (t : ℝ) (_ : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : V (t,x) = 0 := by
    change ⟪v (t,x),gradient χ x⟫ = 0
    rw [hsX x hx,inner_zero_right]
  have hCut {u : SpaceTime → ℝ} (hu : LocallyIntegrable u μ) : Integrable (cutField χ u) μ :=
    integrable_of_closedSlab_compact_factor hu hχc.continuousOn hK (fun _ _ x hx => hs x hx)
  have hVψ : Integrable (fun z => V z*U.potential z) μ :=
    integrable_of_closedSlab_compact_factor hψ hV hK hsV
  have hVp : Integrable (fun z => V z*U.p z) μ :=
    integrable_of_closedSlab_compact_factor hp hV hK hsV
  let L := (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)
  have hXq : Integrable (fun z => (c z)⁻¹*⟪X z,U.q z⟫) μ :=
    integrable_of_closedSlab_compact_operator hq
      (hInv.continuousOn.smul ((L.continuous.comp hX.continuous).continuousOn)) hK
      (fun t _ x hx => by change (c (t,x))⁻¹*⟪gradient χ x,U.q (t,x)⟫ = 0; rw [hsX x hx,inner_zero_left,mul_zero])
  have hWork : Integrable (fun z => ⟪X z,vectorFlux (c z) (v z) (U.q z) (U.p z)⟫) μ := by
    apply (hXq.sub hVp).congr
    exact Eventually.of_forall fun z => by
      simp only [Pi.sub_apply,vectorFlux,inner_sub_right,real_inner_smul_right,V]
      rw [real_inner_comm (v z) (X z)]
      ring
  have ha (i : Fin 3) : ContDiffOn ℝ 1 (A i) S :=
    (hInv.mul (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hX).contDiffOn)).neg
  have haS (i : Fin 3) (z : SpaceTime) (hz : z.2 ∉ K) : A i z = 0 := by
    change -((c z)⁻¹*gradient χ z.2 i) = 0
    simp only [hsX z.2 hz,PiLp.zero_apply,mul_zero,neg_zero]
  have hTerm (i : Fin 3) : Integrable (fun z =>
      ⟪U.q z,axis i⟫*A i z + U.potential z*directional (0,axis i) (A i) z) μ := by
    have h₁ : Integrable (fun z => A i z*⟪axis i,U.q z⟫) μ :=
      integrable_of_closedSlab_compact_operator hq
        ((ha i).continuousOn.smul (continuousOn_const (c := innerSL ℝ (axis i)))) hK
        (fun t _ x hx => by change A i (t,x)*⟪axis i,U.q (t,x)⟫ = 0; rw [haS i _ hx,zero_mul])
    have h₂ : Integrable (fun z => directional (0,axis i) (A i) z*U.potential z) μ :=
      integrable_closedSlab_cutoffDirectional_of_locallyIntegrable hT hψ (ha i) hK (haS i) (0,axis i)
    apply (h₁.add h₂).congr
    exact Eventually.of_forall fun z => by simp only [Pi.add_apply,real_inner_comm (axis i) (U.q z),mul_comm]
  have hSum := integrable_finsetSum Finset.univ (fun i _ => hTerm i)
  refine ⟨(hCut (hG.add hH)).sub hWork,((hCut hG).sub hWork).add hSum,hCut hH,?_,hCut hg⟩
  apply ((hCut hf).add hVψ).congr
  exact Eventually.of_forall fun z => by
    simp only [Pi.add_apply,cutPotentialSource,cutField,V,X]
    rw [mul_comm ⟪v z,gradient χ z.2⟫ (U.potential z)]

end ChaplyginBlowup.Acoustic
