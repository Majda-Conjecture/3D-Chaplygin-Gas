import ChaplyginBlowup.AcousticMassAdjointTest
import ChaplyginBlowup.AcousticJacobiBesselValue
import ChaplyginBlowup.AcousticBesselWeakCommutator
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! Space-smooth and time-C¹ representatives of the actual Jacobi source
coefficients, with one fewer joint derivative than the velocity. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem jacobiBesselValueCoefficient_contDiffOn_one {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v (I ×ˢ (univ : Set Space)))
    (a : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3) (j : Bool × Fin 3) :
    ContDiffOn ℝ 1 (jacobiBesselValueCoefficient a R v i j) (I ×ˢ (univ : Set Space)) := by
  let S := I ×ˢ (univ : Set Space)
  have hJ : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  have hD : ContDiffOn ℝ 1 (velocityJacobian v) S := by
    have h : ContDiffOn ℝ 1 (fun z => (fderivWithin ℝ v S z).comp (inr ℝ ℝ Space)) S :=
      (hv.fderivWithin hJ (m := 1) (by norm_num)).clm_comp contDiffOn_const
    apply h.congr
    rintro ⟨t,x⟩ hz
    have hf := (hv.differentiableOn (by norm_num) (t,x) hz).hasFDerivWithinAt
    exact (hf.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
      (Filter.Eventually.of_forall fun y => ⟨hz.1,mem_univ y⟩)).fderiv
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hSkew : ContDiffOn ℝ 1 (velocitySkew v) S :=
    hD.sub (adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn hD)
  have hg : ContDiff ℝ 1 (fun z : SpaceTime => conjugatingLogGradient a R z.2) :=
    ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).of_le
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  rcases j with ⟨j₀,j⟩
  cases j₀
  · exact P.contDiff.comp_contDiffOn hg.contDiffOn
  · exact (P.contDiff.comp_contDiffOn (hSkew.clm_apply contDiffOn_const)).sub
      (((hv.of_le (by norm_num)).inner ℝ hg.contDiffOn).mul contDiffOn_const)

theorem jacobiBesselValueCoefficient_contDiff_slice
    {v : SpaceTime → Space} {t : ℝ} (hv : ContDiff ℝ ∞ (fun x => v (t,x)))
    (a : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3) (j : Bool × Fin 3) :
    ContDiff ℝ ∞ (fun x => jacobiBesselValueCoefficient a R v i j (t,x)) := by
  have hD : ContDiff ℝ ∞ (fun x => velocityJacobian v (t,x)) := hv.fderiv_right (by simp)
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hSkew : ContDiff ℝ ∞ (fun x => velocitySkew v (t,x)) :=
    hD.sub (adj.toContinuousLinearEquiv.contDiff.comp hD)
  have hg := conjugatingLogGradient_contDiff a hR
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  rcases j with ⟨j₀,j⟩
  cases j₀
  · exact P.contDiff.comp hg
  · exact (P.contDiff.comp (hSkew.clm_apply contDiff_const)).sub
      ((hv.inner ℝ hg).mul contDiff_const)

theorem jacobiBesselMaterialCoefficient_eq_of_C1 {a R t : ℝ}
    {v : SpaceTime → Space} {O : Set SpaceTime} (hO : IsOpen O)
    (i : Fin 3) (j : Bool × Fin 3) {x : Space} (hx : (t,x) ∈ O)
    (hf : ContDiffOn ℝ 1 (jacobiBesselValueCoefficient a R v i j) O) :
    let f := jacobiBesselValueCoefficient a R v i j
    Complex.ofReal (directional (1,0) f (t,x))+∑ k : Fin 3,
      Sobolev.partialCoeff (axis k) (fun y => (f (t,y) : ℂ)) x*(v (t,x) k : ℂ) =
      Complex.ofReal (materialDerivative v f (t,x)) := by
  intro f
  have hd := (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
  have hMap (k : Fin 3) : Sobolev.partialCoeff (axis k) (fun y => (f (t,y) : ℂ)) x =
      Complex.ofReal (directional (0,axis k) f (t,x)) := by
    have hSlice : HasFDerivAt (fun y => (f (t,y) : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ f (t,x)).comp (inr ℝ ℝ Space))) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp (t,x) hd.hasFDerivAt).comp x
        (hasFDerivAt_prodMk_right t x)
    change fderiv ℝ (fun y => (f (t,y) : ℂ)) x (axis k) = _
    rw [hSlice.fderiv]
    rfl
  rw [materialDerivative_eq_coordinate_sum]
  simp only [hMap,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,mul_comm]

end ChaplyginBlowup.Acoustic
