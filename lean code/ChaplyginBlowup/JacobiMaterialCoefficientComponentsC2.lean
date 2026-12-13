import ChaplyginBlowup.JacobiMaterialCoefficientComponents

/-! Read the coefficients of the regularized Jacobi source from their
actual material derivatives. The formula below identifies the complex
fields used in the weak distributional source. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Sobolev

/-- The actual differentiated skew row is read through constant linear
maps. The material rows use only first derivatives at this point. -/
theorem jacobiBesselSkewMaterial_eq {v : SpaceTime → Space} {z : SpaceTime}
    (hV : DifferentiableAt ℝ v z) (hSkew : DifferentiableAt ℝ (velocitySkew v) z)
    (a : ℝ) {R : ℝ} (hR : 0 < R) (i j : Fin 3) :
    let g (w : SpaceTime) := conjugatingLogGradient a R w.2
    let P := Complex.ofRealCLM.comp (EuclideanSpace.proj (i,j) : SpatialMatrixEntries →L[ℝ] ℝ)
    let Q := (axis j i) • Complex.ofRealCLM
    Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (true,j)) z) =
      P (spatialOperatorEntries (materialDerivative v (velocitySkew v) z)) -
        Q (materialDerivative v (fun w => ⟪v w,g w⟫_ℝ) z) := by
  intro g P Q
  let s : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space (axis j))
  let q : ℝ →L[ℝ] ℝ := axis j i • ContinuousLinearMap.id ℝ ℝ
  let F (w : SpaceTime) := ⟪v w,g w⟫_ℝ
  have hG : DifferentiableAt ℝ g z :=
    ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).differentiable (by simp) z
  have hF : DifferentiableAt ℝ F z := (hV.hasFDerivAt.inner ℝ hG.hasFDerivAt).differentiableAt
  have hf : jacobiBesselValueCoefficient a R v i (true,j) =
      (s ∘ velocitySkew v)-(q ∘ F) := by
    funext x
    change velocitySkew v x (axis j) i-F x*(axis j i) = s (velocitySkew v x)-q (F x)
    simp only [s,q,comp_apply,PiLp.proj_apply,ContinuousLinearMap.apply_apply,smul_apply,id_apply,smul_eq_mul]
    ring
  rw [hf]
  change Complex.ofReal (fderiv ℝ ((s ∘ velocitySkew v)-(q ∘ F)) z (1,v z)) = _
  rw [fderiv_sub (s.hasFDerivAt.comp z hSkew.hasFDerivAt).differentiableAt
    (q.hasFDerivAt.comp z hF.hasFDerivAt).differentiableAt,sub_apply]
  change Complex.ofReal (directional (1,v z) (s ∘ velocitySkew v) z-
    directional (1,v z) (q ∘ F) z) = _
  rw [directional_map s _ hSkew,directional_map q _ hF,Complex.ofReal_sub]
  change ((s (materialDerivative v (velocitySkew v) z) : ℝ) : ℂ)-
    ((q (materialDerivative v F z) : ℝ) : ℂ) = _
  have hCast : (q (materialDerivative v F z) : ℂ) = Q (materialDerivative v F z) := by
    simp only [q,Q,smul_apply,id_apply,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul,
      Complex.ofRealCLM_apply]
  rw [hCast]
  exact congrArg (fun r : ℝ => Complex.ofReal r-Q (materialDerivative v F z))
    (spatialOperatorEntries_apply (materialDerivative v (velocitySkew v) z) (i,j)).symm

set_option maxHeartbeats 14000000 in
theorem norm_materialJacobiBesselSkewCoefficient_word_le_of_differentiable {t : ℝ}
    {v : SpaceTime → Space}
    (hv : ∀ x : Space, DifferentiableAt ℝ v (t,x))
    (hΩ : ∀ x : Space, DifferentiableAt ℝ (velocitySkew v) (t,x))
    (a : ℝ) {R : ℝ} (hR : 0 < R) (i j : Fin 3) (l : List Space) :
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let B (x : Space) := spatialOperatorEntries (materialDerivative v (velocitySkew v) (t,x))
    let C (x : Space) := materialDerivative v (fun z => ⟪v z,g z⟫_ℝ) (t,x)
    let P := Complex.ofRealCLM.comp (EuclideanSpace.proj (i,j) : SpatialMatrixEntries →L[ℝ] ℝ)
    let Q := (axis j i) • Complex.ofRealCLM
    ContDiff ℝ ∞ B → ContDiff ℝ ∞ C →
    MemLp (orderedDerivative l B) 2 (volume : Measure Space) →
    MemLp (orderedDerivative l C) 2 (volume : Measure Space) →
    let D := orderedDerivative l (fun x => Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (true,j)) (t,x)))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ ‖P‖*lpNorm (orderedDerivative l B) 2 volume+
        ‖Q‖*lpNorm (orderedDerivative l C) 2 volume := by
  intro g B C P Q hBS hCS hB hC D
  have hBC :
      (fun x => Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (true,j)) (t,x))) =
        (P ∘ B)-(Q ∘ C) := funext fun x => jacobiBesselSkewMaterial_eq (hv x) (hΩ x) a hR i j
  have h₁ := orderedDerivative_linearLp P hBS l hB
  have h₂ := orderedDerivative_linearLp Q hCS l hC
  have hEq : D = orderedDerivative l (P ∘ B)-orderedDerivative l (Q ∘ C) := by
    change orderedDerivative l (fun x => Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (true,j)) (t,x))) = _
    rw [hBC]
    funext x
    exact orderedDerivative_sub isOpen_univ l (P.contDiff.comp hBS).contDiffOn
      (Q.contDiff.comp hCS).contDiffOn (mem_univ x)
  rw [hEq]
  exact ⟨h₁.1.sub h₂.1,(lpNorm_sub_le h₁.1 (by norm_num)).trans (add_le_add h₁.2 h₂.2)⟩

end ChaplyginBlowup.Acoustic
