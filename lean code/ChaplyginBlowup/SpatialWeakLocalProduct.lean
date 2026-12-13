import ChaplyginBlowup.SpatialWeakProduct

/-! A locally smooth coefficient may have only an L² bound at its
top order. Moving its adjoint onto the compactly supported test proves
the product rule whenever the three actual products are square-integrable. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem IsSpatialWeakDerivative.local_coefficient
    {A : Space → K →L[ℝ] K} (hA : ContDiff ℝ ∞ A)
    {e : Space} {u v : HilbertSpatialL2 K} (hu : IsSpatialWeakDerivative e u v)
    (hAu : MemLp (fun x => A x (u x)) 2 (volume : Measure Space))
    (hAv : MemLp (fun x => A x (v x)) 2 (volume : Measure Space))
    (hDAu : MemLp (fun x => fderiv ℝ A x e (u x)) 2 (volume : Measure Space)) :
    IsSpatialWeakDerivative e (hAu.toLp _)
      (hAv.toLp _ + hDAu.toLp _) := by
  intro φ
  let adj : (K →L[ℝ] K) →L[ℝ] (K →L[ℝ] K) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := K) (F := K)).toContinuousLinearEquiv.toContinuousLinearMap
  let ψ (x : Space) := (adj (A x)) (φ x)
  have hAdj : ∀ L : K →L[ℝ] K, adj L = L.adjoint := fun _ => rfl
  have hψs : Function.support ψ ⊆ Function.support (φ : Space → K) := by
    intro x hx
    exact fun h => hx (by simp only [ψ,h,map_zero])
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.of_isClosed_subset
    isClosed_closure (closure_mono hψs)
  have hψd : ContDiff ℝ ∞ ψ := (adj.contDiff.comp hA).clm_apply φ.contDiff
  let test : SpatialTest K := ⟨ψ,hψd,hψc,fun _ _ => trivial⟩
  let dφ : SpatialTest K := TestFunction.lineDerivCLM ℝ e φ
  let dψ : SpatialTest K := TestFunction.lineDerivCLM ℝ e test
  have hLine (η : SpatialTest K) (x : Space) :
      (TestFunction.lineDerivCLM ℝ e η : SpatialTest K) x = fderiv ℝ (η : Space → K) x e := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hDer (x : Space) : dψ x = (fderiv ℝ A x e).adjoint (φ x)+(A x).adjoint (dφ x) := by
    have hA' := (hA.differentiable (by simp) x).hasFDerivAt
    have hφ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hc := (adj.hasFDerivAt.comp x hA').clm_apply hφ
    change (TestFunction.lineDerivCLM ℝ e test : SpatialTest K) x = _
    rw [hLine]
    change fderiv ℝ ψ x e = _
    rw [show fderiv ℝ ψ x = _ from hc.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      Function.comp_apply,hAdj,← hLine φ]
    exact add_comm _ _
  let a : HilbertSpatialL2 K := hAu.toLp _
  let b : HilbertSpatialL2 K := hAv.toLp _
  let c : HilbertSpatialL2 K := hDAu.toLp _
  have hB : ⟪b,spatialTestL2 φ⟫ = ⟪v,spatialTestL2 test⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hAv.coeFn_toLp,spatialTestL2_ae φ,spatialTestL2_ae test] with x hv hp ht
    rw [show b x = A x (v x) from hv,hp,ht]
    change ⟪A x (v x),φ x⟫ = ⟪v x,adj (A x) (φ x)⟫
    rw [hAdj,adjoint_inner_right]
  have hRead : ⟪u,spatialTestL2 dψ⟫ = ⟪c,spatialTestL2 φ⟫+⟪a,spatialTestL2 dφ⟫ := by
    rw [L2.inner_def,L2.inner_def,L2.inner_def,
      ← integral_add (L2.integrable_inner (𝕜 := ℝ) c (spatialTestL2 φ))
        (L2.integrable_inner (𝕜 := ℝ) a (spatialTestL2 dφ))]
    apply integral_congr_ae
    filter_upwards [hDAu.coeFn_toLp,hAu.coeFn_toLp,spatialTestL2_ae φ,
      spatialTestL2_ae dφ,spatialTestL2_ae dψ] with x hdx hx hp hdp ht
    rw [show c x = fderiv ℝ A x e (u x) from hdx,show a x = A x (u x) from hx,hp,hdp,ht,
      hDer,inner_add_right,adjoint_inner_right,adjoint_inner_right]
  change ⟪b+c,spatialTestL2 φ⟫ = -⟪a,spatialTestL2 dφ⟫
  rw [inner_add_left,hB,hu test]
  change -⟪u,spatialTestL2 dψ⟫+⟪c,spatialTestL2 φ⟫ = _
  rw [hRead]
  ring

end ChaplyginBlowup
