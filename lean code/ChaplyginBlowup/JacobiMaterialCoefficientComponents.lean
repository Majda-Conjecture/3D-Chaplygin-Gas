import ChaplyginBlowup.AcousticJacobiBesselValue
import ChaplyginBlowup.AcousticMassAdjointTest
import ChaplyginBlowup.AcousticBesselWeakCommutator
import ChaplyginBlowup.JacobiSkewMaterialBound
import ChaplyginBlowup.JacobiDriftMaterialBound

/-! Read the coefficients of the regularized Jacobi source from their
actual material derivatives. The formula below identifies the complex
fields used in the weak distributional source. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Sobolev

theorem complex_materialDerivative_eq_partialCoeff_sum (v : SpaceTime → Space)
    {f : SpaceTime → ℝ} {t : ℝ} {x : Space} (hf : DifferentiableAt ℝ f (t,x)) :
    Complex.ofReal (materialDerivative v f (t,x)) =
      Complex.ofReal (directional (1,0) f (t,x))+∑ j : Fin 3,
        partialCoeff (axis j) (fun y => (f (t,y) : ℂ)) x*(v (t,x) j : ℂ) := by
  have hPartial (j : Fin 3) :
      partialCoeff (axis j) (fun y => (f (t,y) : ℂ)) x = Complex.ofReal (directional (0,axis j) f (t,x)) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x
      (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))).fderiv
    unfold partialCoeff directional
    change (fderiv ℝ ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ (f ∘ fun y : Space => (t,y))) x) (axis j) = _
    rw [h]
    rfl
  rw [materialDerivative_eq_coordinate_sum]
  simp only [hPartial,Complex.ofReal_add,Complex.ofReal_sum,smul_eq_mul,Complex.ofReal_mul]
  exact congrArg (fun z : ℂ => Complex.ofReal (directional (1,0) f (t,x))+z)
    (Finset.sum_congr rfl fun j _ => mul_comm _ _)

/-- The complex coefficient in the distributional source formula
is the material derivative of the actual real value coefficient. -/
theorem jacobiBesselMaterialCoefficient_eq {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)))
    (a : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3) (j : Bool × Fin 3) (x : Space) :
    let f := jacobiBesselValueCoefficient a R v i j
    Complex.ofReal (directional (1,0) f (t,x))+∑ k : Fin 3,
      partialCoeff (axis k) (fun y => (f (t,y) : ℂ)) x*(v (t,x) k : ℂ) =
      Complex.ofReal (materialDerivative v f (t,x)) := by
  intro f
  have hOpen : IsOpen (I ×ˢ (univ : Set Space)) := hI.prod isOpen_univ
  have hReg : ContDiffOn ℝ ∞ f (I ×ˢ (univ : Set Space)) :=
    jacobiBesselValueCoefficient_contDiffOn_cylinder hI.uniqueDiffOn hv a hR i j
  have hAt : (t,x) ∈ I ×ˢ (univ : Set Space) := ⟨ht,mem_univ x⟩
  have hDer : DifferentiableAt ℝ f (t,x) := (hReg.contDiffAt (hOpen.mem_nhds hAt)).differentiableAt (by simp)
  exact (complex_materialDerivative_eq_partialCoeff_sum v hDer).symm

set_option maxHeartbeats 14000000 in
theorem norm_materialJacobiBesselSkewCoefficient_word_le {I : Set ℝ} (hI : IsOpen I) {t : ℝ}
    (ht : t ∈ I) {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)))
    (a : ℝ) {R : ℝ} (hR : 0 < R) (i j : Fin 3) (l : List Space) :
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let B (x : Space) := spatialOperatorEntries (materialDerivative v (velocitySkew v) (t,x))
    let C (x : Space) := materialDerivative v (fun z => ⟪v z,g z⟫_ℝ) (t,x)
    let P := Complex.ofRealCLM.comp (EuclideanSpace.proj (i,j) : SpatialMatrixEntries →L[ℝ] ℝ)
    let Q := (axis j i) • Complex.ofRealCLM
    MemLp (orderedDerivative l B) 2 (volume : Measure Space) →
    MemLp (orderedDerivative l C) 2 (volume : Measure Space) →
    let D := orderedDerivative l (fun x => Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (true,j)) (t,x)))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ ‖P‖*lpNorm (orderedDerivative l B) 2 volume+
        ‖Q‖*lpNorm (orderedDerivative l C) 2 volume := by
  intro g B C P Q hB hC D
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  have hG : ContDiffOn ℝ ∞ g O := ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).contDiffOn
  have hΩ := velocitySkew_contDiffOn hO hv
  have hF : ContDiffOn ℝ ∞ (fun z => ⟪v z,g z⟫_ℝ) O := hv.inner ℝ hG
  let s : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space (axis j))
  let q : ℝ →L[ℝ] ℝ := axis j i • ContinuousLinearMap.id ℝ ℝ
  have hBC :
      (fun x => Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (true,j)) (t,x))) =
        (P ∘ B)-(Q ∘ C) := by
    funext x
    let d : SpaceTime := (1,v (t,x))
    have hx : (t,x) ∈ O := ⟨ht,mem_univ x⟩
    have hf : jacobiBesselValueCoefficient a R v i (true,j) =
        (s ∘ velocitySkew v)-(q ∘ fun z => ⟪v z,g z⟫_ℝ) := by
      funext x
      change velocitySkew v x (axis j) i-⟪v x,g x⟫_ℝ*(axis j i) =
        s (velocitySkew v x)-q ⟪v x,g x⟫_ℝ
      simp only [s,q,comp_apply,PiLp.proj_apply,ContinuousLinearMap.apply_apply,smul_apply,id_apply,smul_eq_mul]
      ring
    rw [hf]
    change Complex.ofReal (orderedDerivative [d] (fun z => (s ∘ velocitySkew v) z - (q ∘ fun y => ⟪v y,g y⟫_ℝ) z) (t,x)) = _
    rw [orderedDerivative_sub hO _ (s.contDiff.comp_contDiffOn hΩ)
      (q.contDiff.comp_contDiffOn hF) hx]
    change Complex.ofReal (orderedDerivative [d] (s ∘ velocitySkew v) (t,x)-orderedDerivative [d] (q ∘ fun z => ⟪v z,g z⟫_ℝ) (t,x)) = _
    rw [orderedDerivative_map hO _ s hΩ hx,orderedDerivative_map hO _ q hF hx,Complex.ofReal_sub]
    change ((s (materialDerivative v (velocitySkew v) (t,x)) : ℝ) : ℂ)-((q (C x) : ℝ) : ℂ) =
      P (B x)-Q (C x)
    have hCast : (q (C x) : ℂ) = Q (C x) := by
      simp only [q,Q,smul_apply,id_apply,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul,
        Complex.ofRealCLM_apply]
    rw [hCast]
    have hEntry := spatialOperatorEntries_apply (materialDerivative v (velocitySkew v) (t,x)) (i,j)
    exact congrArg (fun r : ℝ => Complex.ofReal r-Q (C x)) hEntry.symm
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : SpaceTime → E)
      (hf : ContDiffOn ℝ ∞ f O) : ContDiff ℝ ∞ (fun x : Space => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  have hBS : ContDiff ℝ ∞ B := spatialOperatorEntries.contDiff.comp
    (hSlice _ (materialDerivative_contDiffOn hO hv hΩ))
  have hCS : ContDiff ℝ ∞ C := hSlice _ (materialDerivative_contDiffOn hO hv hF)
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

theorem norm_materialJacobiBesselWeightCoefficient_word_le (a : ℝ) {R : ℝ} (hR : 0 < R)
    (v : SpaceTime → Space) (t : ℝ) (hv : ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (i j : Fin 3) (l : List Space) :
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let B (x : Space) := materialDerivative v g (t,x)
    let P := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    MemLp (orderedDerivative l B) 2 (volume : Measure Space) →
    let D := orderedDerivative l (fun x => Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (false,j)) (t,x)))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ ‖P‖*lpNorm (orderedDerivative l B) 2 volume := by
  intro g B P hB D
  let p := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have hG : ContDiff ℝ ∞ (conjugatingLogGradient a R) := conjugatingLogGradient_contDiff a hR
  have hg : ContDiff ℝ ∞ g := hG.comp contDiff_snd
  have hBₛ : ContDiff ℝ ∞ B := by
    rw [show B = (fun x => fderiv ℝ (conjugatingLogGradient a R) x (v (t,x))) from
      funext fun x => materialDerivative_conjugatingLogGradient a hR v (t,x)]
    exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply hv
  have hEq : (fun x => Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (false,j)) (t,x))) = P ∘ B := by
    funext x
    change Complex.ofReal (directional (1,v (t,x)) (p ∘ g) (t,x)) = _
    rw [directional_map p _ (hg.differentiable (by simp) _)]
    rfl
  change MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ _
  rw [show D = orderedDerivative l (P ∘ B) from congrArg (orderedDerivative l) hEq]
  exact orderedDerivative_linearLp P hBₛ l hB

end ChaplyginBlowup.Acoustic
