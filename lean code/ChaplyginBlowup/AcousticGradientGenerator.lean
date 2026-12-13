import ChaplyginBlowup.AcousticPotentialFlux
import ChaplyginBlowup.SpatialWeakGradientCurl

/-! The constraint is a property of the original acoustic generator on
spatial H¹ fields. Thus mollification need not modify the physical equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Newtonian

set_option maxHeartbeats 6300000 in
theorem acousticGenerator_vector_eq_weak_gradient
    {c : Space → ℝ} {v : Space → Space} (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    (hP : ∀ i : Fin 3, MemLp (fun x => acousticPrincipal (axis i) (c x) (v x)) ∞
      (volume : Measure Space))
    (hQ : MemLp (fun x => acousticLower (divergence v x) (gradient c x) (fderiv ℝ v x)) ∞
      (volume : Measure Space))
    (hA : MemLp (fun x => acousticPotentialCoefficient (c x) (v x)) ∞ (volume : Measure Space))
    (hA₁ : ContDiff ℝ 1 (fun x => acousticPotentialCoefficient (c x) (v x)))
    {D : ℝ}
    (hAD : ∀ x, ‖fderiv ℝ (fun x => acousticPotentialCoefficient (c x) (v x)) x‖ ≤ D)
    {u : EnergySpace} (hu : u ∈ AcousticGradientConstraint)
    {du : Fin 3 → EnergySpace} (hdu : ∀ i, IsSpatialWeakDerivative (axis i) u (du i)) :
    let M := spatialCoefficientL2 hA
    let De (i : Fin 3) := spatialCoefficientL2 (memLp_spatialCoefficientDerivative hA₁ hAD (axis i))
    acousticVectorL2 ((∑ i : Fin 3, spatialCoefficientL2 (hP i) (du i)) +
      spatialCoefficientL2 hQ u) =
      ∑ i : Fin 3, spatialAxisInsert i (acousticScalarL2 (M (du i) + De i u)) := by
  intro M De
  let q := acousticVectorL2 u
  let dq (i : Fin 3) := acousticVectorL2 (du i)
  have hq : q ∈ gradientSpace (volume : Measure Space) := (mem_acousticGradientConstraint_iff u).1 hu
  have hdq (i) : IsSpatialWeakDerivative (axis i) q (dq i) :=
    (hdu i).compLpL (WithLp.sndL 2 ℝ ℝ Space)
  have hCurl (i j : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), ((du j x).snd) i = ((du i x).snd) j := by
    have he := gradientSpace_weakDerivative_coordinates_eq hq hdq i j
    have he' : (spatialComponent i (dq j) : Space → ℝ) =ᵐ[volume] spatialComponent j (dq i) :=
      Eventually.of_forall (fun x => congrArg (fun y : HilbertSpatialL2 ℝ => y x) he)
    filter_upwards [he',spatialComponent_ae i (dq j),spatialComponent_ae j (dq i),
      acousticVectorL2_ae (du j),acousticVectorL2_ae (du i)] with x hEq h₁ h₂ h₃ h₄
    rw [h₁,h₂] at hEq
    change (dq j x) i = (dq i x) j at hEq
    change dq j x = (du j x).snd at h₃
    change dq i x = (du i x).snd at h₄
    rwa [h₃,h₄] at hEq
  let P (i : Fin 3) := spatialCoefficientL2 (hP i) (du i)
  let Q := spatialCoefficientL2 hQ u
  let G (i : Fin 3) := spatialAxisInsert i (acousticScalarL2 (M (du i) + De i u))
  have hValue (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
      G i x = (c x*(du i x).fst - ⟪v x,(du i x).snd⟫ +
        ((gradient c x) i*(u x).fst - ⟪fderiv ℝ v x (axis i),(u x).snd⟫)) • axis i := by
    let dA := memLp_spatialCoefficientDerivative hA₁ hAD (axis i)
    filter_upwards [spatialAxisInsert_ae i (acousticScalarL2 (M (du i) + De i u)),
      acousticScalarL2_ae (M (du i) + De i u),Lp.coeFn_add (M (du i)) (De i u),
      spatialCoefficientL2_ae hA (du i),spatialCoefficientL2_ae dA u]
      with x h₁ h₂ h₃ h₄ h₅
    change G i x = acousticScalarL2 (M (du i) + De i u) x • axis i at h₁
    change acousticScalarL2 (M (du i) + De i u) x = ((M (du i) + De i u) x).fst at h₂
    change De i u x = fderiv ℝ (fun x => acousticPotentialCoefficient (c x) (v x)) x (axis i) (u x) at h₅
    rw [h₁,h₂,h₃,Pi.add_apply,h₄,h₅,acousticPotentialCoefficient_fderiv
      (hc.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)]
    simp only [acousticPotentialCoefficient_apply]
    have hcg : fderiv ℝ c x (axis i) = (gradient c x) i := by
      rw [← inner_gradient_left,inner_axis]
    rw [hcg]
    rfl
  change acousticVectorL2 ((∑ i, P i)+Q) = ∑ i, G i
  apply Lp.ext
  filter_upwards [acousticVectorL2_ae ((∑ i, P i)+Q), Lp.coeFn_add (∑ i, P i) Q,
    Lp.coeFn_fun_finsetSum Finset.univ P,Lp.coeFn_fun_finsetSum Finset.univ G,
    spatialCoefficientL2_ae hQ u,ae_all_iff.mpr (fun i => spatialCoefficientL2_ae (hP i) (du i)),
    ae_all_iff.mpr hValue,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hCurl i))]
    with x hVec hPQ hPSum hGSum hQx hPx hGx hCurlx
  change acousticVectorL2 ((∑ i, P i)+Q) x = (((∑ i, P i)+Q) x).snd at hVec
  rw [hVec,hPQ,Pi.add_apply,hPSum,hGSum,hQx]
  have hPr (i : Fin 3) : P i x = acousticPrincipal (axis i) (c x) (v x) (du i x) :=
    hPx i
  simp only [hPr,hGx]
  exact acousticGenerator_vector_eq (c x) (divergence v x) (v x) (gradient c x)
    (fderiv ℝ v x) (u x) (fun i => du i x) hCurlx

theorem acousticGenerator_mem {c : Space → ℝ} {v : Space → Space}
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    (hP : ∀ i : Fin 3, MemLp (fun x => acousticPrincipal (axis i) (c x) (v x)) ∞
      (volume : Measure Space))
    (hQ : MemLp (fun x => acousticLower (divergence v x) (gradient c x) (fderiv ℝ v x)) ∞
      (volume : Measure Space))
    (hA : MemLp (fun x => acousticPotentialCoefficient (c x) (v x)) ∞ (volume : Measure Space))
    (hA₁ : ContDiff ℝ 1 (fun x => acousticPotentialCoefficient (c x) (v x)))
    {D : ℝ} (hD : 0 ≤ D)
    (hAD : ∀ x, ‖fderiv ℝ (fun x => acousticPotentialCoefficient (c x) (v x)) x‖ ≤ D)
    {u : EnergySpace} (hu : u ∈ AcousticGradientConstraint)
    {du : Fin 3 → EnergySpace} (hdu : ∀ i, IsSpatialWeakDerivative (axis i) u (du i)) :
    ((∑ i : Fin 3, spatialCoefficientL2 (hP i) (du i)) + spatialCoefficientL2 hQ u) ∈
      AcousticGradientConstraint := by
  apply (mem_acousticGradientConstraint_iff _).2
  rw [acousticGenerator_vector_eq_weak_gradient hc hv hP hQ hA hA₁ hAD hu hdu]
  exact acousticPotentialFlux_gradient_mem hA hA₁ hD hAD hdu

end ChaplyginBlowup.Acoustic
