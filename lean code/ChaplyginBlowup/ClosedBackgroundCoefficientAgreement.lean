import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.JacobiPhysicalCoefficients
import ChaplyginBlowup.ConjugatingWeight

/-! Interior coefficient identities for extensions of the same closed background. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The three Sobolev paths and their endpoint derivatives represent the same closed slab. -/
def ClosedBackgroundSobolevPath.of_eqOn {T : ℝ} {hT : 0 < T}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f g : SpaceTime → E} {offset : E} (P : ClosedBackgroundSobolevPath hT f offset)
    (h : EqOn g f (Icc (0:ℝ) T ×ˢ (univ : Set Space))) : ClosedBackgroundSobolevPath hT g offset :=
  { P with represents := fun t => (P.represents t).mono fun x hx =>
      hx.trans (congrArg (fun y => y-offset) (h (show ((t:ℝ),x) ∈ Icc (0:ℝ) T ×ˢ univ from ⟨t.property,mem_univ _⟩))).symm }

private theorem agree_fderiv {O : Set SpaceTime} (hO : IsOpen O)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : SpaceTime → E}
    (h : EqOn f g O) : EqOn (fderiv ℝ f) (fderiv ℝ g) O := by
  intro z hz
  have he : f =ᶠ[𝓝 z] g := Filter.mem_of_superset (hO.mem_nhds hz) fun _ hp => h hp
  exact he.fderiv_eq

theorem eq_spatial_slice_of_eqOn {E : Type*} {s : Set ℝ} {f g : SpaceTime → E}
    (h : EqOn f g (s ×ˢ (univ : Set Space))) {t : ℝ} (ht : t ∈ s) :
    (fun x => f (t,x)) = fun x => g (t,x) := funext fun x => h (show (t,x) ∈ s ×ˢ univ from ⟨ht,mem_univ _⟩)

theorem ae_slab_of_forall_interior {T : ℝ} {P : SpaceTime → Prop}
    (h : ∀ z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space), P z) : ∀ᵐ z ∂slabVolume T, P z :=
  (ae_restrict_mem (μ := (volume : Measure SpaceTime)) (measurableSet_Ioo.prod MeasurableSet.univ)).mono h

/-- The undrifted and effective curvature of the given physical background
agree with those of the chosen extension everywhere in the open slab. -/
theorem physical_coefficients_eqOn_of_closed_background {T : ℝ}
    {C c : SpaceTime → ℝ} {V v : SpaceTime → Space}
    (hC : EqOn C c (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hV : EqOn V v (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let A (z : SpaceTime) := (C z)⁻¹
    let a (z : SpaceTime) := (c z)⁻¹
    EqOn (fderiv ℝ C) (fderiv ℝ c) O ∧ EqOn (fderiv ℝ V) (fderiv ℝ v) O ∧
    EqOn (velocityJacobian V) (velocityJacobian v) O ∧
    EqOn (relativeMassResidual A V) (relativeMassResidual a v) O ∧
    EqOn (velocityJacobian (momentumResidual A V)) (velocityJacobian (momentumResidual a v)) O ∧
    EqOn (jacobiCurvature A V) (jacobiCurvature a v) O ∧
    EqOn (effectiveJacobiCurvature A V) (effectiveJacobiCurvature a v) O := by
  intro O A a
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hs : O ⊆ Icc (0:ℝ) T ×ˢ (univ : Set Space) := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hc := hC.mono hs
  have hv := hV.mono hs
  have hρ : EqOn A a O := fun z hz => congrArg Inv.inv (hc hz)
  have he : EqOn (chaplyginEnthalpy A) (chaplyginEnthalpy a) O := by
    intro z hz
    simp only [chaplyginEnthalpy,hρ hz]
  have grad : EqOn (spatialGradient (chaplyginEnthalpy A)) (spatialGradient (chaplyginEnthalpy a)) O := by
    intro z hz
    simp only [spatialGradient,agree_fderiv hO he hz]
  have jac {f g : SpaceTime → Space} (h : EqOn f g O) : EqOn (velocityJacobian f) (velocityJacobian g) O := by
    intro z hz
    simp only [velocityJacobian,eq_spatial_slice_of_eqOn h hz.1]
  have mat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : SpaceTime → E}
      (h : EqOn f g O) : EqOn (materialDerivative V f) (materialDerivative v g) O := by
    intro z hz
    simp only [materialDerivative,agree_fderiv hO h hz,hv hz]
  have mass : EqOn (relativeMassResidual A V) (relativeMassResidual a v) O := by
    intro z hz
    simp only [relativeMassResidual,mat hρ hz,hρ hz,spatialDivergence,eq_spatial_slice_of_eqOn hv hz.1]
  have mom : EqOn (momentumResidual A V) (momentumResidual a v) O := by
    intro z hz
    simp only [momentumResidual,mat hv hz,grad hz]
  refine ⟨agree_fderiv hO hc,agree_fderiv hO hv,jac hv,mass,jac mom,?_,?_⟩
  · intro z hz
    simp only [jacobiCurvature,jac grad hz,mass hz,jac hv hz,jac mom hz]
  · intro z hz
    simp only [effectiveJacobiCurvature,jac grad hz,mass hz,jac hv hz,jac mom hz]

end ChaplyginBlowup.Acoustic
