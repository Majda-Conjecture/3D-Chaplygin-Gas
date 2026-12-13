import ChaplyginBlowup.OuterRadialUniformSpatialTrace
import ChaplyginBlowup.BoundedManuscriptRadialEnvelope
import ChaplyginBlowup.ClosedBackgroundPhysicalBudgets

/-! The five physical coefficients share a bounded radial majorant on the
interior slab, including at the spatial origin. Clipping the original
envelope does not increase any of its positive-radius norms. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

theorem exists_bounded_radial_envelope_of_joint_background {T : ℝ} (hT : 0 < T)
    {V : Set SpaceTime} (hV : IsOpen V) (slab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ V)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (hc : ContDiffOn ℝ 2 c V) (hv : ContDiffOn ℝ 2 v V)
    (cpos : ∀ z ∈ V, 0 < c z) {B : ℝ → ℝ} (meas : Measurable B) (dec : AntitoneOn B (Ioi 0))
    (pos : ∀ s > 0, 0 ≤ B s) (finite : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≠ ⊤)
    (cap : ∀ t ∈ Ioo 0 T, ∀ x : Space, 0 < ‖x‖ →
      |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖directional (1,0) v (t,x)‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖velocityJacobian v (t,x)‖ ≤ B ‖x‖ ∧
      |relativeMassResidual (fun z => (c z)⁻¹) v (t,x)| ≤ B ‖x‖) :
    ∃ (A : ℝ → ℝ) (M : ℝ), Measurable A ∧ AntitoneOn A (Ioi 0) ∧
      (∀ r, 0 ≤ A r) ∧ (∀ r, A r ≤ M) ∧
      (∀ p : ℝ≥0∞, eLpNorm A p (volume.restrict (Ioi 0)) ≤ eLpNorm B p (volume.restrict (Ioi 0))) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ A ‖x‖ ∧ ‖directional (1,0) v (t,x)‖ ≤ A ‖x‖ ∧
        ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ A ‖x‖ ∧ ‖velocityJacobian v (t,x)‖ ≤ A ‖x‖ ∧
        |relativeMassResidual (fun z => (c z)⁻¹) v (t,x)| ≤ A ‖x‖ := by
  let ρ (z : SpaceTime) := (c z)⁻¹
  let γ := relativeMassResidual ρ v
  let u (z : SpaceTime) := max |timePartial c z| (max ‖directional (1,0) v z‖
    (max ‖spatialGradient c z‖ (max ‖velocityJacobian v z‖ |γ z|)))
  have dn : ContinuousOn (timePartial c) V :=
    (hc.continuousOn_fderiv_of_isOpen hV (by norm_num)).clm_apply continuousOn_const
  have dv : ContinuousOn (directional (1,0) v) V :=
    (hv.continuousOn_fderiv_of_isOpen hV (by norm_num)).clm_apply continuousOn_const
  have g := (spatialGradient_contDiffOn_one_of_two hV hc).continuousOn
  have j := velocityJacobian_continuousOn_of_contDiffOne hV (hv.of_le (by norm_num))
  have mass : ContinuousOn γ V := (relativeMassResidual_contDiffOn_one_of_two hV
    (hc.inv (fun z hz => (cpos z hz).ne')) hv (fun z hz => (inv_pos.mpr (cpos z hz)).ne')).continuousOn
  have joint : ContinuousOn u V := dn.abs.sup (dv.norm.sup (g.norm.sup (j.norm.sup mass.abs)))
  have un (z) : 0 ≤ u z := (abs_nonneg _).trans (le_max_left _ _)
  have gradientNorm (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      ‖spatialGradient c (t,x)‖ = ‖fderiv ℝ (fun y => c (t,y)) x‖ := by
    have hx : (t,x) ∈ V := slab ⟨ht,mem_univ x⟩
    rw [spatialGradient_slice ((hc.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)),
      gradient,LinearIsometryEquiv.norm_map]
  let f (t : Icc (0:ℝ) T) (x : Space) := u (t,x)
  have jf : Continuous (Function.uncurry f) := joint.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => slab ⟨p.1.property,mem_univ p.2⟩)
  have bf (t : Icc (0:ℝ) T) (ht : (t:ℝ) ∈ Ioo 0 T) (x : Space) (hx : 0 < ‖x‖) : ‖f t x‖ ≤ B ‖x‖ := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := cap t ht x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (un _)]
    change max _ (max _ (max ‖spatialGradient c (t,x)‖ (max _ _))) ≤ _
    rw [gradientNorm t t.property]
    exact max_le h₁ (max_le h₂ (max_le h₃ (max_le h₄ h₅)))
  obtain ⟨G,cont,rep⟩ := bounded_path_of_interior_radial_envelope hT f jf dec pos finite bf
  let path : C(Icc (0:ℝ) T, Space →ᵇ ℝ) := ⟨G,cont⟩
  obtain ⟨A,am,ad,ap,ac,al,lift⟩ := exists_bounded_physical_radial_envelope meas dec pos (norm_nonneg path)
  refine ⟨A,‖path‖,am,ad,ap,ac,al,?_⟩
  intro t ht x
  let s : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
  have hb : ‖G s x‖ ≤ ‖path‖ := ((G s).norm_coe_le_norm x).trans (path.norm_coe_le_norm s)
  rw [rep] at hb
  have h := lift ‖x‖ ‖f s x‖ hb (bf s ht x)
  rw [Real.norm_eq_abs,abs_of_nonneg (un _)] at h
  change max _ (max _ (max ‖spatialGradient c (t,x)‖ (max _ _))) ≤ _ at h
  rw [gradientNorm t s.property] at h
  simpa only [max_le_iff] using h

end ChaplyginBlowup.Acoustic
