import ChaplyginBlowup.SoundBackgroundOffShellResidual
import ChaplyginBlowup.SoundNewtonResidualRegularity
import ChaplyginBlowup.ClosedSobolevJacobiCurvatureBound

/-! The exact old layer supplies the vanishing residuals and their zero
Sobolev traces to the Chapter 3 inverse on the closed construction slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 7500000 in
theorem soundResidual_eqOn_zero_of_soundEquations {T : ℝ} (hT : 0 < T)
    {U : Set SpaceTime} (hU : IsOpen U) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 2 c U) (hv : ContDiffOn ℝ 2 v U)
    (hSU : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U)
    (hExact : SoundEquations (fun t x => v (t,x)) (fun t x => c (t,x)) T) :
    EqOn (soundResidual v c) 0 (Icc (0:ℝ) T ×ˢ (univ : Set Space)) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hClose : S ⊆ closure O := by
    rw [show O = Ioo (0:ℝ) T ×ˢ (univ : Set Space) from rfl,closure_prod_eq,closure_Ioo hT.ne,closure_univ]
  have hCont := (soundResidual_contDiffOn_one_of_two hU hv hc).continuousOn.mono hSU
  apply EqOn.of_subset_closure (s := O) (t := S) _ hCont continuousOn_const hOS hClose
  rintro ⟨t,x⟩ ht
  have h₀ : t ∈ Ioo 0 T := ht.1
  have hAt := hU.mem_nhds (hSU (hOS ht))
  have hdc := (hc.contDiffAt hAt).differentiableAt (by norm_num)
  have hdv := (hv.contDiffAt hAt).differentiableAt (by norm_num)
  have htC : derivWithin (fun s => c (s,x)) (Ici 0) t = directional (1,0) c (t,x) :=
    (slice_derivative hdc).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ h₀.1.le)
  have htV : derivWithin (fun s => v (s,x)) (Ici 0) t = directional (1,0) v (t,x) :=
    (slice_derivative hdv).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ h₀.1.le)
  obtain ⟨hm,hp⟩ := hExact t ⟨h₀.1.le,h₀.2⟩ x
  change derivWithin (fun s => c (s,x)) (Ici 0) t+fderiv ℝ (fun y => c (t,y)) x (v (t,x)) =
    c (t,x)*divergence (fun y => v (t,y)) x at hm
  change derivWithin (fun s => v (s,x)) (Ici 0) t+fderiv ℝ (fun y => v (t,y)) x (v (t,x)) =
    c (t,x) • gradient (fun y => c (t,y)) x at hp
  rw [htC] at hm
  rw [htV] at hp
  change soundResidual v c (t,x) = (0,0)
  unfold soundResidual
  rw [materialDerivative_eq_time_add_spatial_of_differentiableAt hdc,
    materialDerivative_eq_time_add_spatial_of_differentiableAt hdv,spatialGradient_slice hdc]
  exact Prod.ext (sub_eq_zero.mpr hp) (sub_eq_zero.mpr hm)

set_option maxHeartbeats 6800000 in
theorem exactClosedBackground_inverse_residuals {T : ℝ} (hT : 0 < T)
    {U : Set SpaceTime} (hU : IsOpen U) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 2 c U) (hv : ContDiffOn ℝ 2 v U)
    (hSU : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U)
    (hPos : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), 0 < c z)
    (hExact : SoundEquations (fun t x => v (t,x)) (fun t x => c (t,x)) T) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let γ := relativeMassResidual (fun y => (c y)⁻¹) v
    let e := momentumResidual (fun y => (c y)⁻¹) v
    let Γ : List Space → Trace T (HilbertSpatialL2 ℝ) := 0
    let Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries) := 0
    EqOn γ 0 S ∧ EqOn e 0 S ∧ EqOn (velocityJacobian e) 0 S ∧
      (∀ m (t : I), HasSpatialWeakDerivativesTo m (fun w => Γ w t)) ∧
      (∀ (t : I), (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) ∧
      (∀ m (t : I), HasSpatialWeakDerivativesTo m (fun w => Ebg w t)) ∧
      (∀ (t : I), (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
        spatialOperatorEntries (velocityJacobian e (t,x))) := by
  intro I S γ e Γ Ebg
  have hRes := soundResidual_eqOn_zero_of_soundEquations hT hU hc hv hSU hExact
  have hγ : EqOn γ 0 S := by
    intro z hz
    change relativeMassResidual (fun y => (c y)⁻¹) v z = 0
    rw [relativeMassResidual_inv_sound_eq_neg_soundResidual_div (hPos z hz).ne',hRes hz]
    simp
  have he : EqOn e 0 S := by
    intro z hz
    change momentumResidual (fun y => (c y)⁻¹) v z = 0
    rw [momentumResidual_inv_sound_eq_soundResidual_fst ((hc.contDiffAt (hU.mem_nhds (hSU hz))).differentiableAt (by norm_num)),hRes hz]
    rfl
  have heJ : EqOn (velocityJacobian e) 0 S := by
    rintro ⟨t,x⟩ ht
    have hz : (fun y => e (t,y)) = 0 := funext fun y => he ⟨ht.1,mem_univ y⟩
    change fderiv ℝ (fun y => e (t,y)) x = 0
    rw [hz]
    simp
  refine ⟨hγ,he,heJ,?_,?_,?_,?_⟩
  · intro m t w d hw φ
    simp [Γ]
  · intro t
    filter_upwards [Lp.coeFn_zero (μ := (volume : Measure Space)) (E := ℝ) (p := 2)] with x hx
    change (0 : HilbertSpatialL2 ℝ) x = γ (t,x)
    exact hx.trans (hγ ⟨t.property,mem_univ x⟩).symm
  · intro m t w d hw φ
    simp [Ebg]
  · intro t
    filter_upwards [Lp.coeFn_zero (μ := (volume : Measure Space)) (E := SpatialMatrixEntries) (p := 2)] with x hx
    change (0 : HilbertSpatialL2 SpatialMatrixEntries) x = spatialOperatorEntries (velocityJacobian e (t,x))
    rw [hx,heJ ⟨t.property,mem_univ x⟩]
    change (0 : SpatialMatrixEntries) = spatialOperatorEntries 0
    rw [map_zero]

end ChaplyginBlowup.Acoustic
