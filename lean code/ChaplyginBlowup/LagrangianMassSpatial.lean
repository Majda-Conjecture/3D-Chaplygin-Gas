import ChaplyginBlowup.LagrangianFlowSpatial
import ChaplyginBlowup.SlabPointwiseAlgebra
import ChaplyginBlowup.TimeOperatorTrace

/-! Actual inverse-square-root mass and half the relative continuity residual. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The normalisation and continuity residual, acting by scalar multiplication. -/
def massNormalisationCoefficient (X : SpaceTime → Space) (ρ : SpaceTime → ℝ)
    (z : SpaceTime) : Space →L[ℝ] Space :=
  (Real.sqrt (lagrangianMass X ρ z))⁻¹ • 1

def halfMassResidualCoefficient (X v : SpaceTime → Space) (ρ : SpaceTime → ℝ)
    (z : SpaceTime) : Space →L[ℝ] Space :=
  (relativeMassResidual ρ v (flowLift X z) / 2) • 1

/-- The two actual scalar families on the real spatial Hilbert space. -/
structure MassSpatialFamily (T : ℝ) (X v : SpaceTime → Space) (ρ : SpaceTime → ℝ) where
  normalise : ℝ → SpatialL2 →L[ℝ] SpatialL2
  halfResidual : ℝ → SpatialL2 →L[ℝ] SpatialL2
  normalise_continuous : ContinuousOn normalise (Icc 0 T)
  halfResidual_continuous : ContinuousOn halfResidual (Icc 0 T)
  normalise_derivative : ∀ t ∈ Ioo 0 T, HasDerivAt normalise (-(halfResidual t * normalise t)) t
  normalise_ae : ∀ t ∈ Icc 0 T, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space),
    normalise t u a = massNormalisationCoefficient X ρ (t,a) (u a)
  halfResidual_ae : ∀ t ∈ Icc 0 T, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space),
    halfResidual t u a = halfMassResidualCoefficient X v ρ (t,a) (u a)

set_option maxHeartbeats 2300000 in
theorem exists_massSpatialFamily {T : ℝ} {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hRbound : HasBoundedTimeDerivativesOnSlab T (massNormalisationCoefficient X ρ))
    (hΓbound : HasBoundedTimeDerivativesOnSlab T (halfMassResidualCoefficient X v ρ)) :
    Nonempty (MassSpatialFamily T X v ρ) := by
  let γ := relativeMassResidual ρ v
  let C := massNormalisationCoefficient X ρ
  let H := halfMassResidualCoefficient X v ρ
  have hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hρpos y hy).ne'
  have hC : ContDiffOn ℝ ∞ C O :=
    (inverseSqrtMass_contDiffOn hO hX hρ hmap hw).smul contDiffOn_const
  have hγ := relativeMassResidual_contDiffOn hU hρ hv (fun y hy => (hρpos y hy).ne')
  have hH : ContDiffOn ℝ ∞ H O :=
    ((hγ.comp (contDiff_fst.contDiffOn.prodMk hX) hmap).div_const 2).smul contDiffOn_const
  obtain ⟨R,R',hRc,_,hRdiff,hRrep⟩ := exists_spatialOperators_of_boundedTimeDerivatives hO hSlab hC hRbound
  obtain ⟨Γ,_,hΓc,_,_,hΓrep⟩ := exists_spatialOperators_of_boundedTimeDerivatives hO hSlab hH hΓbound
  have hTime (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      directional (1,0) C (t,a) = -(H (t,a) * C (t,a)) := by
    have ho := hSlab (show (t,a) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨ht, mem_univ _⟩)
    have hd := inverseSqrtMass_hasDerivAt hO hU hX hv hρ hmap hflow hMass ho (hw _ ho)
    have h' := hasDerivAt_timeSlice (z := (t,a))
      ((hC.contDiffAt (hO.mem_nhds ho)).differentiableAt (by simp))
    refine h'.deriv.symm.trans ((hd.smul_const (1 : Space →L[ℝ] Space)).deriv.trans ?_)
    change (-(γ (flowLift X (t,a)) / 2) * (Real.sqrt (lagrangianMass X ρ (t,a)))⁻¹) •
      (1 : Space →L[ℝ] Space) = -(H (t,a) * C (t,a))
    apply ContinuousLinearMap.ext
    intro q
    simp only [H, C, halfMassResidualCoefficient, massNormalisationCoefficient, mul_apply_eq_comp,
      smul_apply, one_apply_eq_self, neg_apply, neg_mul, neg_smul, smul_smul, γ]
  have hAlg (t : ℝ) (ht : t ∈ Icc 0 T) : R' t = -(Γ t * R t) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hRrep t ht u, hΓrep t ht (R t u), Lp.coeFn_neg (Γ t (R t u))] with a hr hg hn
    change R' t u a = (-(Γ t (R t u))) a
    change (-(Γ t (R t u))) a = -(Γ t (R t u) a) at hn
    rw [hr.2, hn, hg.1, hr.1, hTime t ht a, neg_apply, mul_apply_eq_comp]
  exact ⟨⟨R,Γ,hRc,hΓc,fun t ht => hAlg t (Ioo_subset_Icc_self ht) ▸ hRdiff t ht,
    fun t ht u => (hRrep t ht u).mono fun a ha => ha.1,
    fun t ht u => (hΓrep t ht u).mono fun a ha => ha.1⟩⟩

theorem MassSpatialFamily.normalise_commutes {T : ℝ} {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} (m : MassSpatialFamily T X v ρ) (f : FlowSpatialFamily T X v)
    {t : ℝ} (ht : t ∈ Icc 0 T) (u : SpatialL2) :
    m.normalise t (f.gradient t u) = f.gradient t (m.normalise t u) := by
  apply Lp.ext
  filter_upwards [m.normalise_ae t ht (f.gradient t u), m.normalise_ae t ht u,
    f.gradient_ae t ht u, f.gradient_ae t ht (m.normalise t u)] with a hR hR' hA hA'
  rw [hR, hA', hR', hA]
  simp only [massNormalisationCoefficient, smul_apply, one_apply_eq_self, map_smul]

end ChaplyginBlowup.Acoustic
