import ChaplyginBlowup.TimeGraphClosedSlabCoefficient
import ChaplyginBlowup.AcousticBesselComponentGraphs
import ChaplyginBlowup.AcousticWeightedForces

/-! Restore the actual real Jacobi source from the six smoothed
acoustic fields. The time graph uses the same physical coefficients
and has zero initial value. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- The coefficients of a row of the regularized Jacobi source. The
first three indices multiply the regularized density gradient. The
other three multiply the individual divergence terms. -/
def jacobiBesselValueCoefficient (a R : ℝ) (v : SpaceTime → Space)
    (i : Fin 3) (j : Bool × Fin 3) (z : SpaceTime) : ℝ :=
  let g := conjugatingLogGradient a R z.2
  if j.1 then velocitySkew v z (axis j.2) i-⟪v z,g⟫*(axis j.2 i) else g i

theorem jacobiBesselValueCoefficient_contDiffOn_cylinder {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)))
    (a : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3) (j : Bool × Fin 3) :
    ContDiffOn ℝ ∞ (jacobiBesselValueCoefficient a R v i j) (I ×ˢ (univ : Set Space)) := by
  let J := I ×ˢ (univ : Set Space)
  have hJ : UniqueDiffOn ℝ J := hI.prod uniqueDiffOn_univ
  have hD : ContDiffOn ℝ ∞ (velocityJacobian v) J := by
    have h : ContDiffOn ℝ ∞ (fun z => (fderivWithin ℝ v J z).comp (inr ℝ ℝ Space)) J :=
      (hv.fderivWithin hJ (m := ∞) (by simp)).clm_comp contDiffOn_const
    apply h.congr
    rintro ⟨t,x⟩ hz
    have hf := (hv.differentiableOn (by simp) (t,x) hz).hasFDerivWithinAt
    exact (hf.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
      (Eventually.of_forall fun y => ⟨hz.1,mem_univ y⟩)).fderiv
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hSkew : ContDiffOn ℝ ∞ (velocitySkew v) J :=
    hD.sub (adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn hD)
  have hg : ContDiff ℝ ∞ (fun z : SpaceTime => conjugatingLogGradient a R z.2) :=
    (conjugatingLogGradient_contDiff a hR).comp contDiff_snd
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  rcases j with ⟨j₀,j⟩
  cases j₀
  · exact P.contDiff.comp_contDiffOn hg.contDiffOn
  · exact (P.contDiff.comp_contDiffOn (hSkew.clm_apply contDiffOn_const)).sub
      ((hv.inner ℝ hg.contDiffOn).mul contDiffOn_const)

set_option maxHeartbeats 19500000 in
theorem exists_jacobiBesselValue_graph {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space))) (i : Fin 3)
    (X Q : Fin 3 → H1 (E := Sobolev.SpatialL2) T)
    (hX : ∀ j, trace hT (X j) (leftEndpoint hT.le) = 0)
    (hQ : ∀ j, trace hT (Q j) (leftEndpoint hT.le) = 0)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    let a' := jacobiBesselValueCoefficient a R v i
    let A (j : Bool × Fin 3) (z : SpaceTime) := a' j z • ContinuousLinearMap.id ℝ ℂ
    (∀ j z, z ∈ Icc 0 T ×ˢ (univ : Set Space) → ‖A j z‖ ≤ C) →
    (∀ j z, z ∈ Ioo 0 T ×ˢ (univ : Set Space) → ‖directional (1,0) (A j) z‖ ≤ D) →
    let Z := H1 (E := Sobolev.SpatialL2) T
    let U (j : Bool × Fin 3) : Z := if j.1 then X j.2 else Q j.2
    ∃ W : Z,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (W : Graph T Sobolev.SpatialL2).fst t x =
          ∑ j : Bool × Fin 3, A j (t,x) ((U j : Graph T Sobolev.SpatialL2).fst t x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (W : Graph T Sobolev.SpatialL2).snd t x = ∑ j : Bool × Fin 3,
          (directional (1,0) (A j) (t,x) ((U j : Graph T Sobolev.SpatialL2).fst t x)+
            A j (t,x) ((U j : Graph T Sobolev.SpatialL2).snd t x))) ∧
      trace hT W (leftEndpoint hT.le) = 0 := by
  intro a' A hAb hDb
  intro Z U
  have hU (j : Bool × Fin 3) : trace hT (U j) (leftEndpoint hT.le) = 0 := by
    rcases j with ⟨j₀,j⟩
    cases j₀ <;> simp [U,hX,hQ]
  have hA (j : Bool × Fin 3) : ContDiffOn ℝ ∞ (A j) (Icc 0 T ×ˢ (univ : Set Space)) :=
    (jacobiBesselValueCoefficient_contDiffOn_cylinder (uniqueDiffOn_Icc hT) hv a hR i j).smul contDiffOn_const
  have hExists (j : Bool × Fin 3) : ∃ V : Z,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (V : Graph T Sobolev.SpatialL2).fst t x = A j (t,x) ((U j : Graph T Sobolev.SpatialL2).fst t x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (V : Graph T Sobolev.SpatialL2).snd t x =
          directional (1,0) (A j) (t,x) ((U j : Graph T Sobolev.SpatialL2).fst t x)+
            A j (t,x) ((U j : Graph T Sobolev.SpatialL2).snd t x)) ∧
      trace hT V (leftEndpoint hT.le) = 0 := by
    have hGraph := exists_timeSpatialCoefficient_graph_on_closedSlab hT hC hD
      (A j) ((hA j).mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
      (hA j).continuousOn (hAb j) (hDb j) (U j)
    rcases hGraph with ⟨V,hV,hDV,hVt⟩
    refine ⟨V,hV,hDV,?_⟩
    apply Lp.ext
    filter_upwards [hVt (leftEndpoint hT.le),Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x hx h₀
    rw [hU j,h₀] at hx
    change trace hT V (leftEndpoint hT.le) x =
      A j (leftEndpoint hT.le,x) (0:ℂ) at hx
    rw [map_zero] at hx
    exact hx.trans h₀.symm
  choose V hV hDV hV₀ using hExists
  let W : Z := ∑ j : Bool × Fin 3, V j
  refine ⟨W,?_,?_,?_⟩
  · filter_upwards [graphValue_sum_ae V,ae_all_iff.mpr hV] with t hs hTerms
    filter_upwards [hs,ae_all_iff.mpr hTerms] with x hx he
    exact hx.trans (Finset.sum_congr rfl fun j _ => he j)
  · filter_upwards [graphDerivative_sum_ae V,ae_all_iff.mpr hDV] with t hs hTerms
    filter_upwards [hs,ae_all_iff.mpr hTerms] with x hx he
    exact hx.trans (Finset.sum_congr rfl fun j _ => he j)
  · change (ContinuousMap.evalCLM ℝ (leftEndpoint hT.le)) (trace hT (∑ j, V j)) = 0
    rw [map_sum,map_sum]
    exact Finset.sum_eq_zero (fun j _ => hV₀ j)

set_option maxHeartbeats 19500000 in
theorem exists_real_jacobiBesselValue_graph {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space))) (i : Fin 3)
    (X Q : Fin 3 → H1 (E := Sobolev.SpatialL2) T)
    (hX : ∀ j, trace hT (X j) (leftEndpoint hT.le) = 0)
    (hQ : ∀ j, trace hT (Q j) (leftEndpoint hT.le) = 0)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    let a' := jacobiBesselValueCoefficient a R v i
    let A (j : Bool × Fin 3) (z : SpaceTime) := a' j z • ContinuousLinearMap.id ℝ ℂ
    (∀ j z, z ∈ Icc 0 T ×ˢ (univ : Set Space) → ‖A j z‖ ≤ C) →
    (∀ j z, z ∈ Ioo 0 T ×ˢ (univ : Set Space) → ‖directional (1,0) (A j) z‖ ≤ D) →
    ∃ G : H1 (E := ScalarL2) T,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (G : Graph T ScalarL2).fst t x =
          ∑ j : Bool × Fin 3, a' j (t,x)*
            ((if j.1 then (X j.2 : Graph T Sobolev.SpatialL2).fst t x
              else (Q j.2 : Graph T Sobolev.SpatialL2).fst t x).re)) ∧
      trace hT G (leftEndpoint hT.le) = 0 := by
  intro a' A hAb hDb
  have hGraph := exists_jacobiBesselValue_graph hT hR hv i X Q hX hQ hC hD hAb hDb
  rcases hGraph with ⟨W,hW,_,hW₀⟩
  let P := Complex.reCLM.compLpL 2 (volume : Measure Space)
  let G : H1 (E := ScalarL2) T :=
    ⟨mapGraph T P W,mapGraph_mem_H1 hT P W.property⟩
  refine ⟨G,?_,?_⟩
  · have hL := P.coeFn_compLpL (μ := timeMeasure T) (W : Graph T Sobolev.SpatialL2).fst
    filter_upwards [hL,hW] with t hL hs
    filter_upwards [Complex.reCLM.coeFn_compLpL ((W : Graph T Sobolev.SpatialL2).fst t),hs] with x hx he
    change (P.compLpL 2 (timeMeasure T) (W : Graph T Sobolev.SpatialL2).fst) t x = _
    rw [hL,hx,he,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases j with ⟨j₀,j⟩
    cases j₀ <;> simp [A,a',Complex.smul_re]
  · rw [show trace hT G = _ from trace_mapGraph hT P W]
    change P (trace hT W (leftEndpoint hT.le)) = 0
    rw [hW₀,map_zero]

end ChaplyginBlowup.Acoustic
