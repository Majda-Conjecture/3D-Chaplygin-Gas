import ChaplyginBlowup.SoundSpeed
import ChaplyginBlowup.VectorPotential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The divergence of the cofactor matrix and the Piola transformation for three-dimensional diffeomorphisms. -/
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ChaplyginBlowup.Piola
open VectorPotential

def jacobian (X : Space → Space) (a : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => partialDerivative (fun z => X z i) j a

private theorem coord_smooth {X : Space → Space} (hX : ContDiff ℝ 2 X) (i : Fin 3) :
    ContDiff ℝ 2 (fun z => X z i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hX

private theorem partial_diff {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Differentiable ℝ (partialDerivative f i) :=
  ((hf.fderiv_right (m := 1) le_rfl).clm_apply (contDiff_const (c := axis i))).differentiable one_ne_zero

private def crossEntry (f g : Space → ℝ) (i : Fin 3) (a : Space) : ℝ :=
  partialDerivative f (i+1) a * partialDerivative g (i+2) a -
  partialDerivative f (i+2) a * partialDerivative g (i+1) a

private theorem cross_diff {f g : Space → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (i : Fin 3) :
    Differentiable ℝ (crossEntry f g i) :=
  ((partial_diff hf (i+1)).mul (partial_diff hg (i+2))).sub
    ((partial_diff hf (i+2)).mul (partial_diff hg (i+1)))

private theorem cross_divergence {f g : Space → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (a : Space) :
    (∑ i : Fin 3, partialDerivative (crossEntry f g i) i a) = 0 := by
  let d := partialDerivative
  have term (i : Fin 3) : d (crossEntry f g i) i a =
      d f (i+1) a * d (d g (i+2)) i a + d g (i+2) a * d (d f (i+1)) i a -
      (d f (i+2) a * d (d g (i+1)) i a + d g (i+1) a * d (d f (i+2)) i a) := by
    let j := i+1
    let k := i+2
    have hj : DifferentiableAt ℝ (fun z => d f j z*d g k z) a := (partial_diff hf j a).mul (partial_diff hg k a)
    have hk : DifferentiableAt ℝ (fun z => d f k z*d g j z) a := (partial_diff hf k a).mul (partial_diff hg j a)
    change fderiv ℝ (fun z => d f j z*d g k z-d f k z*d g j z) a (axis i) = _
    rw [fderiv_fun_sub hj hk,sub_apply,fderiv_fun_mul (partial_diff hf j a) (partial_diff hg k a),
      fderiv_fun_mul (partial_diff hf k a) (partial_diff hg j a)]
    rfl
  change (∑ i : Fin 3, d (crossEntry f g i) i a) = 0
  simp only [Fin.sum_univ_three,term,Fin.reduceAdd]
  dsimp only [d]
  rw [partialDerivative_comm f hf 1 0 a,partialDerivative_comm f hf 2 0 a,partialDerivative_comm f hf 2 1 a,
    partialDerivative_comm g hg 1 0 a,partialDerivative_comm g hg 2 0 a,partialDerivative_comm g hg 2 1 a]
  ring

def column (X : Space → Space) (j : Fin 3) (a : Space) : Space :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm (fun i =>
    crossEntry (fun y => X y (j+1)) (fun y => X y (j+2)) i a)

private theorem column_diff {X : Space → Space} (hX : ContDiff ℝ 2 X) (j : Fin 3) :
    Differentiable ℝ (column X j) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.differentiable.comp
    (differentiable_pi.mpr fun i => cross_diff (coord_smooth hX (j+1)) (coord_smooth hX (j+2)) i)

theorem cofactor_column_divergence {X : Space → Space} (hX : ContDiff ℝ 2 X) (j : Fin 3) (a : Space) :
    divergence (column X j) a = 0 := by
  have he (i : Fin 3) : fderiv ℝ (column X j) a (axis i) i =
      partialDerivative (crossEntry (fun y => X y (j+1)) (fun y => X y (j+2)) i) i a :=
    (fderiv_coordinate (column X j) a (column_diff hX j a) i (axis i)).symm
  simp only [divergence,he,cross_divergence (coord_smooth hX _) (coord_smooth hX _)]

theorem column_adjugate (X : Space → Space) (a : Space) (i j : Fin 3) :
    column X j a i = (jacobian X a).adjugate i j := by
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp [column,crossEntry,jacobian] <;> ring

theorem jacobian_eq_matrix {X : Space → Space} {a : Space} (hX : DifferentiableAt ℝ X a) :
    jacobian X a = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ X a).toLinearMap := by
  ext i j
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply]
  exact fderiv_coordinate X a hX i (axis j)

private theorem apply_matrix {X : Space → Space} {a : Space} (hX : DifferentiableAt ℝ X a) (z : Space) (k : Fin 3) :
    fderiv ℝ X a z k = ∑ i, jacobian X a k i * z i := by
  have hexp : (∑ i : Fin 3, z i • axis i) = z := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  have he (i : Fin 3) : jacobian X a k i = fderiv ℝ X a (axis i) k := fderiv_coordinate X a hX k (axis i)
  conv_lhs => rw [← hexp]
  rw [map_sum]
  simp [he,map_smul,mul_comm]

theorem jacobian_column {X : Space → Space} {a : Space} (hX : DifferentiableAt ℝ X a) (j : Fin 3) :
    fderiv ℝ X a (column X j a) = (jacobian X a).det • axis j := by
  ext k
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M k j) (Matrix.mul_adjugate (jacobian X a))
  rw [apply_matrix hX]
  simp only [column_adjugate]
  change ((jacobian X a)*(jacobian X a).adjugate) k j = _
  refine he.trans ?_
  by_cases h : k = j <;> simp [axis,h]

def adjugatePull (X u : Space → Space) (a : Space) : Space :=
  ∑ j : Fin 3, u (X a) j • column X j a

private theorem divergence_sum {f : Fin 3 → Space → Space} {a : Space}
    (hf : ∀ j, DifferentiableAt ℝ (f j) a) :
    divergence (fun y => ∑ j, f j y) a = ∑ j, divergence (f j) a := by
  simp only [divergence,fderiv_fun_sum (fun i _ => hf i),sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  exact Finset.sum_comm

theorem adjugate_piola {X u : Space → Space} (hX : ContDiff ℝ 2 X) (a : Space)
    (hu : DifferentiableAt ℝ u (X a)) :
    divergence (adjugatePull X u) a = (jacobian X a).det * divergence u (X a) := by
  have hdX := hX.differentiable (by norm_num) a
  let Z (j : Fin 3) (y : Space) := u (X y) j
  have hZ (j : Fin 3) : DifferentiableAt ℝ (Z j) a :=
    ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt.comp _ hu).comp _ hdX
  have chain (j : Fin 3) : fderiv ℝ (Z j) a (column X j a) =
      (jacobian X a).det * fderiv ℝ u (X a) (axis j) j := by
    let L := (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
    have h : HasFDerivAt (Z j) ((L.comp (fderiv ℝ u (X a))).comp (fderiv ℝ X a)) a :=
      (L.hasFDerivAt.comp _ hu.hasFDerivAt).comp _ hdX.hasFDerivAt
    rw [h.fderiv,ContinuousLinearMap.comp_apply,jacobian_column hdX,map_smul]
    rfl
  change divergence (fun y => ∑ j, Z j y • column X j y) a = _
  have ht (j : Fin 3) : DifferentiableAt ℝ (fun y => Z j y • column X j y) a :=
    (hZ j).smul (column_diff hX j a)
  rw [divergence_sum ht,divergence,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [divergence_scalar_velocity (hZ j) (column_diff hX j a),cofactor_column_divergence hX,mul_zero,zero_add,chain]

/-- Matrix inverse of the actual spatial derivative, acting on a physical vector. -/
def inverseAction (X : Space → Space) (a z : Space) : Space :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ((jacobian X a)⁻¹ *ᵥ (fun i => z i))

def piolaPull (X u : Space → Space) (a : Space) : Space :=
  (jacobian X a).det • inverseAction X a (u (X a))

private theorem inverseAction_smul (X : Space → Space) (a : Space) (r : ℝ) (z : Space) :
    inverseAction X a (r • z) = r • inverseAction X a z := by
  ext i
  exact congrFun (Matrix.mulVec_smul (jacobian X a)⁻¹ r (fun j => z j)) i

theorem piolaPull_eq_adjugate {X : Space → Space} (hJ : ∀ a, 0 < (jacobian X a).det)
    (u : Space → Space) : piolaPull X u = adjugatePull X u := by
  funext a
  let F := jacobian X a
  let z := fun i => u (X a) i
  have hi := (F.det_smul_inv_mulVec_eq_cramer z (isUnit_iff_ne_zero.mpr (hJ a).ne')).trans
    (F.cramer_eq_adjugate_mulVec z)
  ext i
  change (F.det • (F⁻¹ *ᵥ z)) i = _
  rw [hi]
  change (∑ j, F.adjugate i j*z j) = (∑ j : Fin 3, z j • column X j a) i
  simp [column_adjugate,F,mul_comm]

private theorem adjugatePull_diff {X u : Space → Space} (hX : ContDiff ℝ 2 X) (hu : Differentiable ℝ u) :
    Differentiable ℝ (adjugatePull X u) := by
  let hd := hu.comp (hX.differentiable (by norm_num))
  apply Differentiable.fun_sum
  intro j _
  exact (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiable.comp hd).smul (column_diff hX j))

theorem restore_adjugate {X : Space → Space} {a : Space} (hX : DifferentiableAt ℝ X a)
    (u : Space → Space) : fderiv ℝ X a (adjugatePull X u a) = (jacobian X a).det • u (X a) := by
  have expand : (∑ j : Fin 3, u (X a) j • axis j) = u (X a) := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (u (X a))
  rw [adjugatePull,map_sum]
  simp only [map_smul,jacobian_column hX]
  conv_rhs => rw [← expand,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,smul_smul,mul_comm]

private theorem det_diff {X : Space → Space} (hX : ContDiff ℝ 2 X) :
    Differentiable ℝ (fun a => (jacobian X a).det) := by
  have triple (i j k : Fin 3) : Differentiable ℝ
      (fun a => jacobian X a 0 i * jacobian X a 1 j * jacobian X a 2 k) :=
    ((partial_diff (coord_smooth hX 0) i).mul (partial_diff (coord_smooth hX 1) j)).mul
      (partial_diff (coord_smooth hX 2) k)
  simp only [Matrix.det_fin_three]
  exact (((((triple 0 1 2).sub (triple 0 2 1)).sub (triple 1 0 2)).add
    (triple 1 2 0)).add (triple 2 0 1)).sub (triple 2 1 0)

/-- A classical flux has pointwise differentiable components and zero divergence. -/
def ClassicalDivFree (w : Space → Space) : Prop :=
  Differentiable ℝ w ∧ ∀ y, divergence w y = 0

private theorem transformed_div_free {X : Space ≃ₜ Space} (hX : ContDiff ℝ 2 (X : Space → Space))
    (hY : Differentiable ℝ (X.symm : Space → Space)) (hJ : ∀ a, 0 < (jacobian X a).det)
    (w : Space → Space) : ClassicalDivFree w ↔ ClassicalDivFree (adjugatePull X w) := by
  have hdX := hX.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  constructor
  · rintro ⟨hw,hdiv⟩
    refine ⟨adjugatePull_diff hX hw,fun a => ?_⟩
    rw [adjugate_piola hX a (hw (X a)),hdiv,mul_zero]
  · rintro ⟨hW,hdiv⟩
    let recov (a : Space) := (jacobian X a).det⁻¹ • fderiv ℝ (X : Space → Space) a (adjugatePull X w a)
    have hDF := (hX.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have hrec : Differentiable ℝ recov :=
      ((det_diff hX).inv fun a => (hJ a).ne').smul (hDF.clm_apply hW)
    have he (a : Space) : recov a = w (X a) := by
      dsimp only [recov]
      rw [restore_adjugate (hdX a),inv_smul_smul₀ (hJ a).ne']
    have hrestore : recov ∘ (X.symm : Space → Space) = w := by
      funext y
      exact (he (X.symm y)).trans (congrArg w (X.apply_symm_apply y))
    have hw : Differentiable ℝ w := hrestore ▸ (hrec.comp hY)
    refine ⟨hw,fun y => ?_⟩
    obtain ⟨a,rfl⟩ := X.surjective y
    have h := hdiv a
    rw [adjugate_piola hX a (hw (X a))] at h
    exact (mul_eq_zero.mp h).resolve_left (hJ a).ne'

private theorem massPull_eq_piola {X : Space → Space} (u : Space → Space) {ρ ρ₀ : Space → ℝ}
    (hm : ∀ a, ρ (X a)*(jacobian X a).det = ρ₀ a) :
    (fun a => ρ₀ a • inverseAction X a (u (X a))) = piolaPull X (fun y => ρ y • u y) := by
  funext a
  rw [piolaPull,← hm a,inverseAction_smul,smul_smul,mul_comm]

/-- Pointwise zero divergence in either coordinate system, for a differentiable mass flux. -/
theorem mass_divergence_iff (X : Space ≃ₜ Space) (hX : ContDiff ℝ 2 (X : Space → Space))
    (hJ : ∀ a, 0 < (jacobian X a).det) (u : Space → Space) {ρ ρ₀ : Space → ℝ}
    (hm : ∀ a, ρ (X a)*(jacobian X a).det = ρ₀ a)
    (hw : Differentiable ℝ (fun y => ρ y • u y)) :
    (∀ y, divergence (fun z => ρ z • u z) y = 0) ↔
      (∀ a, divergence (fun z => ρ₀ z • inverseAction X z (u (X z))) a = 0) := by
  rw [massPull_eq_piola u hm,piolaPull_eq_adjugate hJ]
  constructor
  · intro h a
    rw [adjugate_piola hX a (hw (X a)),h,mul_zero]
  · intro h y
    obtain ⟨a,rfl⟩ := X.surjective y
    have ha := h a
    rw [adjugate_piola hX a (hw (X a))] at ha
    exact (mul_eq_zero.mp ha).resolve_left (hJ a).ne'

/-- The Piola identity gives the divergence of the transformed field.
Under the mass change of variables, the mass flux is differentiable and divergence-free in one coordinate system if and only if it is so in the other. -/
theorem lemma_2_5 (X : Space ≃ₜ Space) (hX : ContDiff ℝ 2 (X : Space → Space))
    (hY : Differentiable ℝ (X.symm : Space → Space))
    (hJ : ∀ a, 0 < (jacobian X a).det) (u : Space → Space) (hu : Differentiable ℝ u) :
    (∀ a, divergence (piolaPull X u) a = (jacobian X a).det * divergence u (X a)) ∧
    ∀ ρ ρ₀ : Space → ℝ, (∀ a, ρ (X a)*(jacobian X a).det = ρ₀ a) →
      (ClassicalDivFree (fun y => ρ y • u y) ↔
       ClassicalDivFree (fun a => ρ₀ a • inverseAction X a (u (X a)))) := by
  refine ⟨fun a => ?_,fun ρ ρ₀ hm => ?_⟩
  · rw [piolaPull_eq_adjugate hJ,adjugate_piola hX a (hu (X a))]
  · rw [massPull_eq_piola u hm,piolaPull_eq_adjugate hJ]
    exact transformed_div_free hX hY hJ _

end ChaplyginBlowup.Piola
