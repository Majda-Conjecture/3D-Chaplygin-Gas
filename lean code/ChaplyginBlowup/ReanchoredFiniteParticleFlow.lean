import ChaplyginBlowup.ParticleFlowContDiffTwo
import ChaplyginBlowup.ClosedSlabJointFlow

/-! Reanchor the original particle flow at an interior time of a larger
slab. The same trajectories supply the joint two derivatives. -/

noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff NNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 12500000 in
/-- The particle flow on a larger interval can be initialized at any time
in that interval. Its joint derivatives come from the original ODE. -/
theorem exists_contDiffTwo_particleFlow_with_anchor {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) (s : Icc (0:ℝ) T) :
    let v (z : SpaceTime) := A.field (projIcc 0 T hT.le z.1) z.2
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ 1 v S →
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      Continuous X ∧ Continuous Y ∧ (∀ x, X (s,x) = x) ∧
      (∀ t x, HasDerivAt (fun r => X (r,x)) (v (t,X (t,x))) t) ∧
      ContDiffOn ℝ 2 X S ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x))) ∧
      ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => Y (t,x)) := by
  intro v S hV
  obtain ⟨G,P,hId,hODE,hComp,hC,_,hP,hPX,hInt⟩ := exists_smooth_particleFlowPaths hT.le A
  let K := ‖A.derivative.field‖₊
  have hLip (t : ℝ) : LipschitzWith K (fun x => v (t,x)) := by
    let r := projIcc 0 T hT.le t
    apply lipschitzWith_of_nnnorm_fderiv_le ((A.smooth r).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (A.field r : Space → Space) x‖ ≤ ‖A.derivative.field‖
    rw [← A.derivativeField_eq]
    exact ((A.derivative.field r).norm_coe_le_norm x).trans (A.derivative.field.norm_coe_le_norm r)
  have hv : Continuous v := continuous_eval.comp
    ((A.field.continuous.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  obtain ⟨G',hId',hODE',_,hDist',_⟩ := exists_particleFlow (v := fun t x => v (t,x)) hv hLip
  have hG : G = G' := by
    funext t q x
    have he : (fun r => G r q x) = fun r => G' r q x :=
      ODE_solution_unique_univ (s := fun _ => (univ : Set Space))
        (fun t => (hLip t).lipschitzOnWith) (fun t => ⟨hODE t q x,mem_univ _⟩)
        (fun t => ⟨hODE' t q x,mem_univ _⟩) ((hId q x).trans (hId' q x).symm)
    exact congrFun he t
  have hDist (t q : ℝ) (x y : Space) : dist (G t q x) (G t q y) ≤ Real.exp ((K:ℝ)*|t-q|)*dist x y := by
    rw [hG]
    exact hDist' t q x y
  have hAnti (t : ℝ) : AntilipschitzWith ⟨Real.exp ((K:ℝ)*|t|),(Real.exp_pos _).le⟩ (G t 0) := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro x y
    have h := hDist 0 t (G t 0 x) (G t 0 y)
    rw [hComp,hComp,hId,hId,zero_sub,abs_neg] at h
    exact h
  let X₀ (z : SpaceTime) := G z.1 0 z.2
  have hXs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (G t 0) := by
    let ev : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
    rw [show G t 0 = ev ∘ P from funext fun x => (hPX x t).symm]
    exact ev.contDiff.comp hP
  have hUnit (t : Icc (0:ℝ) T) (x : Space) : IsUnit (velocityJacobian X₀ (t,x)) :=
    (jacobian_isUnit_of_antilipschitz ((hXs t).differentiable (by simp) x) (hAnti t)).1
  have hClosed := closedSlabFlowRegularity_of_particlePaths (X := X₀) (v := v) hT A hP hPX
    (fun t x => by
      change A.field t x = A.field (projIcc 0 T hT.le t) x
      rw [projIcc_of_mem _ t.property,Subtype.eta]) hInt hUnit
  have hX₁ := hClosed.contDiffOn_one hT hV.continuousOn (fun t => (hXs t).differentiable (by simp))
  obtain ⟨B,hB,hDiff⟩ := exists_continuous_spatial_differential_of_particleJacobian (X := X₀) hT.le A hP hPX hInt
  have hJ₁ := hClosed.contDiffOn_one_jacobian hT hB hDiff
  have hX₂ := flow_contDiffOn_two_of_path_and_spatialVariation hT hX₁ hV hJ₁
    (fun t ht => (hXs ⟨t,ht⟩).differentiable (by simp)) (fun t ht x => hClosed.path_rate ⟨t,ht⟩ x)
  have hGC (t q : ℝ) : Continuous (G t q) := hC.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  let Φ₀ (t : ℝ) := particleFlowHomeomorph G hId hComp hGC t 0
  have hYs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (G 0 t) := by
    let L (x : Space) : Space ≃L[ℝ] Space := ContinuousLinearEquiv.unitsEquiv ℝ Space (hUnit t x).unit
    apply (Φ₀ t).contDiff_symm (f₀' := L) _ (hXs t)
    intro x
    change HasFDerivAt (G t 0) (L x : Space →L[ℝ] Space) x
    rw [show (L x : Space →L[ℝ] Space) = velocityJacobian X₀ (t,x) from (hUnit t x).unit_spec]
    exact ((hXs t).differentiable (by simp) x).hasFDerivAt
  let Φ (t : ℝ) := particleFlowHomeomorph G hId hComp hGC t s
  refine ⟨Φ,hC.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
    hC.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)), hId s,
    fun t x => hODE t s x,?_,?_,?_⟩
  · let F (z : SpaceTime) := (z.1,G 0 s z.2)
    have hBack : ContDiff ℝ 2 (G 0 s) := (hYs s).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
    have hF : ContDiff ℝ 2 F := contDiff_fst.prodMk (hBack.comp contDiff_snd)
    apply (hX₂.comp hF.contDiffOn (fun z hz => ⟨hz.1,mem_univ _⟩)).congr
    exact fun z _ => (hComp z.1 0 s z.2).symm
  · intro t
    change ContDiff ℝ ∞ (G t s)
    rw [show G t s = G t 0 ∘ G 0 s from funext fun x => (hComp t 0 s x).symm]
    exact (hXs t).comp (hYs s)
  · intro t
    change ContDiff ℝ ∞ (G s t)
    rw [show G s t = G s 0 ∘ G 0 t from funext fun x => (hComp s 0 t x).symm]
    exact (hXs s).comp (hYs t)

end ChaplyginBlowup.Acoustic
