import ChaplyginBlowup.LagrangianMassAdjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth physical tests obtained from compactly supported Lagrangian tensor tests. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions Matrix

namespace ChaplyginBlowup.Acoustic

/-- The actual pulled-back density and Jacobian product is smooth on the slab. -/
theorem lagrangianMass_contDiffOn {O U : Set SpaceTime} (hO : IsOpen O)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} (hX : ContDiffOn ℝ ∞ X O)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hmap : MapsTo (flowLift X) O U) :
    ContDiffOn ℝ ∞ (lagrangianMass X ρ) O := by
  let F (z : SpaceTime) := Piola.jacobian (fun b => X (z.1, b)) z.2
  have hJ := velocityJacobian_contDiffOn hO hX
  have hE (i j : Fin 3) : ContDiffOn ℝ ∞ (fun z => F z i j) O := by
    let L : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (axis j))
    apply (L.contDiff.comp_contDiffOn hJ).congr
    intro z hz
    have hXd := (hX.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hs : DifferentiableAt ℝ (fun b => X (z.1, b)) z.2 :=
      hXd.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
    dsimp only [F]
    rw [Piola.jacobian_eq_matrix hs]
    simp [L, velocityJacobian, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, axis]
  have hD : ContDiffOn ℝ ∞ (fun z => (F z).det) O := by
    simp only [Matrix.det_fin_three]
    exact ((((((hE 0 0).mul (hE 1 1)).mul (hE 2 2)).sub
      (((hE 0 0).mul (hE 1 2)).mul (hE 2 1))).sub
      (((hE 0 1).mul (hE 1 0)).mul (hE 2 2))).add
      (((hE 0 1).mul (hE 1 2)).mul (hE 2 0))).add
      (((hE 0 2).mul (hE 1 0)).mul (hE 2 1)) |>.sub
      (((hE 0 2).mul (hE 1 1)).mul (hE 2 0))
  exact (hρ.comp (contDiff_fst.contDiffOn.prodMk hX) hmap).mul hD

/-- A compactly supported smooth time test and spatial test determine a
physical test after the inverse square-root mass scaling. -/
theorem exists_tensorPhysicalTest {T : ℝ} {O U : TopologicalSpace.Opens SpaceTime}
    {X Y : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiffOn ℝ ∞ Y U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hXY : MapsTo (flowLift X) O U) (hYX : MapsTo (flowLift Y) U O)
    (hLeft : ∀ z ∈ O, flowLift Y (flowLift X z) = z)
    (hRight : ∀ z ∈ U, flowLift X (flowLift Y z) = z)
    (hOs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (φ : 𝓓(TimeSobolev.timeInterior T, ℝ))
    {e : Space → Space} (he : ContDiff ℝ ∞ e) (hec : HasCompactSupport e) :
    ∃ ψ : 𝓓(U, Space),
      EqOn ((ψ : SpaceTime → Space) ∘ flowLift X)
        (fun z => ((Real.sqrt (lagrangianMass X ρ z))⁻¹ * φ z.1) • e z.2) O := by
  classical
  let b (z : SpaceTime) := ((Real.sqrt (lagrangianMass X ρ z))⁻¹ * φ z.1) • e z.2
  let Ψ (y : SpaceTime) := if y ∈ (U : Set SpaceTime) then b (flowLift Y y) else 0
  let K := tsupport (φ : ℝ → ℝ) ×ˢ tsupport e
  have hKO : K ⊆ O := fun _ hz => hOs ⟨φ.tsupport_subset hz.1, mem_univ _⟩
  have hK : IsCompact K := φ.hasCompactSupport.prod hec
  have hIm : IsCompact (flowLift X '' K) :=
    hK.image_of_continuousOn ((continuous_fst.continuousOn.prodMk hX.continuousOn).mono hKO)
  have hImU : flowLift X '' K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hXY (hKO hz)
  have hSupp : Function.support Ψ ⊆ flowLift X '' K := by
    intro y hny
    have hy : y ∈ (U : Set SpaceTime) := by
      by_contra h
      exact hny (if_neg h)
    have hφ : φ y.1 ≠ 0 := by
      intro h0
      exact hny (by simp [Ψ, b, flowLift, h0])
    have he' : e (Y y) ≠ 0 := by
      intro h0
      exact hny (by simp [Ψ, b, flowLift, h0])
    exact ⟨flowLift Y y, ⟨subset_closure hφ, subset_closure he'⟩, hRight y hy⟩
  have hTs : tsupport Ψ ⊆ flowLift X '' K := closure_minimal hSupp hIm.isClosed
  have hw' : ∀ z ∈ O, (Real.sqrt (lagrangianMass X ρ z)) ≠ 0 :=
    fun z hz => (Real.sqrt_pos.2 (hw z hz)).ne'
  have hm := ((lagrangianMass_contDiffOn O.isOpen hX hρ hXY).sqrt
    (fun z hz => (hw z hz).ne')).inv hw'
  have hb : ContDiffOn ℝ ∞ b O :=
    (hm.mul ((φ.contDiff.comp contDiff_fst).contDiffOn)).smul ((he.comp contDiff_snd).contDiffOn)
  have hΨon : ContDiffOn ℝ ∞ Ψ U :=
    (hb.comp (contDiff_fst.contDiffOn.prodMk hY) hYX).congr (fun y hy => if_pos hy)
  have hΨ : ContDiff ℝ ∞ Ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (U : Set SpaceTime)
    · exact hΨon.contDiffAt (U.isOpen.mem_nhds hy)
    · apply (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq
      filter_upwards [hIm.isClosed.isOpen_compl.mem_nhds (fun h => hy (hImU h))] with z hz
      by_contra h
      exact hz (hSupp h)
  let ψ : 𝓓(U, Space) := ⟨Ψ, hΨ, hIm.of_isClosed_subset (isClosed_tsupport Ψ) hTs, hTs.trans hImU⟩
  refine ⟨ψ, ?_⟩
  intro z hz
  change Ψ (flowLift X z) = b z
  dsimp only [Ψ]
  rw [if_pos (hXY hz), hLeft z hz]

end ChaplyginBlowup.Acoustic
