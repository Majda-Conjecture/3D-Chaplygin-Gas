import ChaplyginBlowup.ClosedSpatialJetComposition
import ChaplyginBlowup.PiolaCoefficientSpatialAlgebra
import ChaplyginBlowup.NormalisedMaterialEquation

/-! Spatial jets of the actual pulled-back fields and Lagrangian mass. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem contDiffOn_one_pullSpatialSliceJets {T : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : SpaceTime → Space} {f : SpaceTime → E}
    (hXs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hfs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => f (t,x)))
    (hX : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) (slabInterior T))
    (hf : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => f (z.1,x)) z.2) (slabInterior T))
    (n : ℕ) :
    ContDiffOn ℝ 1 (fun z : SpaceTime =>
      iteratedFDeriv ℝ n (fun x => (f ∘ flowLift X) (z.1,x)) z.2) (slabInterior T) :=
  contDiffOn_one_iteratedSpatialComposition (S := (slabInterior T : Set SpaceTime))
    (O := (slabInterior T : Set SpaceTime)) (A := f) (B := X) n
    (contDiffOn_one_of_spatialJet_zero (hX 0))
    (fun z hz => (show (z.1,X z) ∈ (slabInterior T : Set SpaceTime) from ⟨hz.1,mem_univ _⟩))
    (fun z hz => (hfs ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt)
    (fun z hz => (hXs ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt)
    (fun k _ => hf k) (fun k _ => hX k)

private def flowDeterminant (A : Space →L[ℝ] Space) : ℝ :=
  Matrix.det (fun (i j : Fin 3) => A (axis j) i)

private theorem flowDeterminant_contDiff : ContDiff ℝ ∞ flowDeterminant := by
  have h (i j : Fin 3) : ContDiff ℝ ∞ (fun A : Space →L[ℝ] Space => A (axis j) i) :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (axis j))).contDiff
  let M (A : Space →L[ℝ] Space) : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => A (axis j) i
  let p (A : Space →L[ℝ] Space) :=
    M A 0 0*M A 1 1*M A 2 2-M A 0 0*M A 1 2*M A 2 1-
    M A 0 1*M A 1 0*M A 2 2+M A 0 1*M A 1 2*M A 2 0+
    M A 0 2*M A 1 0*M A 2 1-M A 0 2*M A 1 1*M A 2 0
  change ContDiff ℝ ∞ (fun A : Space →L[ℝ] Space => (M A).det)
  rw [show (fun A : Space →L[ℝ] Space => (M A).det) = p from
    funext fun A => Matrix.det_fin_three (M A)]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub
    (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add
    (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub
    (((h 0 2).mul (h 1 1)).mul (h 2 0))

set_option maxHeartbeats 16000000 in
theorem lagrangianMass_spatialSliceJets_of_C1 {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hXs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hρs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => ρ (t,x)))
    (hX : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) (slabInterior T))
    (hρ : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => ρ (z.1,x)) z.2) (slabInterior T)) :
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => lagrangianMass X ρ (t,x))) ∧
    ∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime =>
      iteratedFDeriv ℝ k (fun x => lagrangianMass X ρ (z.1,x)) z.2) (slabInterior T) := by
  let S := slabInterior T
  let F := velocityJacobian X
  let D := ρ ∘ flowLift X
  let B (z : SpaceTime) := (D z,F z)
  let L (p : ℝ × (Space →L[ℝ] Space)) := p.1*flowDeterminant p.2
  have hL : ContDiff ℝ ∞ L := contDiff_fst.mul (flowDeterminant_contDiff.comp contDiff_snd)
  have hEq (t : Icc (0:ℝ) T) : (fun x => lagrangianMass X ρ (t,x)) = fun x => L (B (t,x)) := by
    funext x
    change ρ (flowLift X (t,x))*(Piola.jacobian (fun a => X (t,a)) x).det =
      ρ (flowLift X (t,x))*flowDeterminant (velocityJacobian X (t,x))
    congr 1
    rw [Piola.jacobian_eq_matrix ((hXs t).differentiable (by simp) x)]
    apply congrArg Matrix.det
    ext i j
    simp [flowDeterminant,velocityJacobian,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,axis]
  have hFs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => F (t,x)) := (hXs t).fderiv_right (by simp)
  have hd (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => D (t,x)) := (hρs t).comp (hXs t)
  have hD (k : ℕ) := contDiffOn_one_pullSpatialSliceJets hXs hρs hX hρ k
  have hF := velocityJacobian_spatialJet_contDiffOn_one (X := X) hX
  have hJs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => B (t,x)) := (hd t).prodMk (hFs t)
  refine ⟨fun t => (hEq t).symm ▸ (hL.comp (hJs t)),?_⟩
  intro k
  have hs (z : SpaceTime) (hz : z ∈ S) := (hd ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt (x := z.2)
  have ht (z : SpaceTime) (hz : z ∈ S) := (hFs ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt (x := z.2)
  have hB (j : ℕ) := contDiffOn_one_iteratedSpatialPair j hs ht (hD j) (hF j)
  have h := contDiffOn_one_iteratedSpatialMap (f := B) (L := L) k
    (fun z hz => (hJs ⟨z.1,Ioo_subset_Icc_self hz.1⟩).contDiffAt) (fun _ _ => hL.contDiffAt) hB
  apply h.congr
  intro z hz
  rw [hEq ⟨z.1,Ioo_subset_Icc_self hz.1⟩]

end ChaplyginBlowup.Acoustic
