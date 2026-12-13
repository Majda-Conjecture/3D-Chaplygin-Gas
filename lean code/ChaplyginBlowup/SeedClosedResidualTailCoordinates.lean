import ChaplyginBlowup.SoundProfileClosedResidual
import ChaplyginBlowup.SeedPeriodicKnownForceOnSlab
import ChaplyginBlowup.SeedPeriodicFastProductForm

/-! For coefficients of order at least the truncation order, the fast
linear term has an empty index set. The quadratic terms use every pair
in the finite ansatz, including pairs involving its first profile. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem closed_phase_product_of_normal {I : Set ℝ} {φ : SpaceTime → ℝ} {m : SpaceTime → Space}
    (z : SpaceTime) (ht : z.1 ∈ I) (dφ : DifferentiableOn ℝ φ (I ×ˢ (univ : Set Space)))
    (normal : m z = gradient (fun x => φ (z.1,x)) z.2) (U Y : SoundState) :
    soundSpaceOperator U ((fderivWithin ℝ φ (I ×ˢ (univ : Set Space)) z).smulRight Y) =
      profileFastProduct (m z) U Y := by
  let A := fderivWithin ℝ φ (I ×ˢ (univ : Set Space)) z
  have column (j : Fin 3) : A (0,axis j) = m z j := calc
    _ = fderiv ℝ (fun x => φ (z.1,x)) z.2 (axis j) :=
      (congrArg (fun D : Space →L[ℝ] ℝ => D (axis j)) (fderiv_spaceSlice dφ ht z.2)).symm
    _ = ⟪m z,axis j⟫_ℝ := by rw [normal,inner_gradient_left]
    _ = _ := Newtonian.inner_axis _ _
  have basis : ∑ j : Fin 3, m z j • axis j = m z := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (m z)
  rw [slow_product_as_coordinate_products]
  calc
    _ = ∑ j : Fin 3, m z j • periodicFastProductForm U Y (axis j) := by
      apply Finset.sum_congr rfl
      intro j _
      change profileFastProductAtNormal (axis j) U (A (0,axis j) • Y) = _
      rw [column,map_smul]
      rfl
    _ = periodicFastProductForm U Y (∑ j : Fin 3, m z j • axis j) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := by rw [basis]; rfl

theorem residual_tail_coordinate_expansion {T : ℝ} {N k : ℕ} (hN : 1 ≤ N) (tail : N ≤ k)
    (W : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (m : SpaceTime → Space) (V : ℕ → SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let D (j : ℕ) (y : SpaceTime × ℝ) := fderivWithin ℝ (V j) Ω y
    let J (j : ℕ) (y : SpaceTime × ℝ) := fderiv ℝ (fun x => V j ((y.1.1,x),y.2)) y.1.2
    DifferentiableOn ℝ φ S → (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2) →
    (∀ j ∈ Finset.Icc 1 N, DifferentiableOn ℝ (V j) Ω) →
    ∀ y ∈ Ω, soundProfileCoefficientWithin S N k W φ V y =
      (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j=k),
        (soundJetResidual (W y.1) ((D j y).comp (inl ℝ SpaceTime ℝ))+
          soundSpaceOperator (V j y) (fderivWithin ℝ W S y.1)))+
      (∑ ij ∈ profileLevelPairs 1 N k, ∑ h : Fin 3,
        profileFastProduct (axis h) (V ij.1 y) (J ij.2 y (axis h)))+
      ∑ ij ∈ profileLevelPairs 1 N (k+1),
        profileFastProduct (m y.1) (V ij.1 y) (D ij.2 y (0,1)) := by
  intro I S Ω D J dφ normal reg y hy
  have empty : (Finset.Icc 1 N).filter (fun j => j-1=k) = ∅ := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.notMem_empty,iff_false]
    omega
  simp only [soundProfileCoefficientWithin,profileResidualCoefficient,empty,Finset.sum_empty,add_zero]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro ij hij
    have right := (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).2
    rw [slow_product_as_coordinate_products]
    apply Finset.sum_congr rfl
    intro h _
    apply congrArg (profileFastProduct (axis h) (V ij.1 y))
    exact congrArg (fun D : Space →L[ℝ] SoundState => D (axis h))
      (profile_spatial_fderiv_within (I := I) (reg ij.2 right) y hy).symm
  · apply Finset.sum_congr rfl
    intro ij _
    exact closed_phase_product_of_normal y.1 hy.1.1 dφ (normal y.1 hy.1) _ _

end ChaplyginBlowup.Seed
