import ChaplyginBlowup.SeedWeightedSpatialGradientJets
import ChaplyginBlowup.SeedClosedTimeSpatialJacobianCommutation
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! Read the spatial Jacobian in eq:physical-flow-class from the actual
position field. The physical inverse derivative is evaluated at the
forward particle when the inverse matrix is expressed in the labels. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

theorem fderiv_displacement_eq {P : Space → Space} (smooth : Differentiable ℝ P) :
    fderiv ℝ (fun x => P x-x) = fun x => fderiv ℝ P x-1 := by
  funext x
  exact ((smooth x).hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv

theorem inverse_label_jacobian_perturbation_eq (Φ : ℝ → Space ≃ₜ Space) (t : ℝ)
    (forward : Differentiable ℝ (Φ t : Space → Space))
    (backward : Differentiable ℝ ((Φ t).symm : Space → Space)) :
    (fun x => inverseFlowJacobian (fun z : SpaceTime => Φ z.1 z.2) (t,x)-1) =
      (fderiv ℝ (fun x => (Φ t).symm x-x)) ∘ (Φ t : Space → Space) := by
  rw [fderiv_displacement_eq backward]
  funext x
  exact congrArg (fun A : Space →L[ℝ] Space => A-1)
    (inverseFlowJacobian_eq_fderiv_symm Φ t x forward backward)

set_option maxHeartbeats 6100000 in
theorem exists_weighted_forward_deformation_jets_from_position :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R H K A : ℝ}, 0 < T → 1 ≤ H → 1 ≤ K → 0 ≤ A →
    ∀ X : SpaceTime → Space,
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let U (i : Fin 3) (t : I) (x : Space) :=
      iteratedDerivWithin i.val (fun s => X (s,x)) I (t:ℝ) - (if i.val = 0 then x else 0)
    ContDiffOn ℝ ∞ X S →
    (∀ (i : Fin 3) (t : I) (m : ℕ), let F := iteratedFDeriv ℝ m (U i t)
      MemLp F 2 ν ∧ lpNorm F 2 ν ≤ H*weight m A K ∧ ∀ x, conjugatingWeight a R x*‖F x‖ ≤ H*weight m A K) →
    ∀ (i : Fin 3) (t : I) (m : ℕ),
      let M (x : Space) := iteratedDerivWithin i.val (fun s => velocityJacobian X (s,x)-1) I (t:ℝ)
      let F := iteratedFDeriv ℝ m M
      let budget := (H*K*Real.exp (C*(1+A)*(2:ℝ)^16))*weight m (A+(1+A)) K
      MemLp F 2 ν ∧ lpNorm F 2 ν ≤ budget ∧ ∀ x, conjugatingWeight a R x*‖F x‖ ≤ budget := by
  obtain ⟨C,hC,shift⟩ := exists_spatial_gradient_shift_cost
  refine ⟨C,hC,?_⟩
  intro T a R H K A ht hH hK hA X I S ν U smooth data
  obtain ⟨first,second,commute⟩ := closed_time_derivatives_spatialJacobian ht smooth
  have slice {X' : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X' S) (t : I) : ContDiff ℝ ∞ (fun x => X' (t,x)) :=
    hX.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have diff (i : Fin 3) (t : I) : ContDiff ℝ ∞ (U i t) := by
    fin_cases i
    · change ContDiff ℝ ∞ (fun x => X (t,x)-x)
      exact (slice smooth t).sub contDiff_id
    · change ContDiff ℝ ∞ (fun x => iteratedDerivWithin 1 (fun s => X (s,x)) I t-0)
      simpa only [iteratedDerivWithin_one,sub_zero] using slice first t
    · change ContDiff ℝ ∞ (fun x => iteratedDerivWithin 2 (fun s => X (s,x)) I t-0)
      simpa only [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one,sub_zero] using slice second t
  intro i t m M F budget
  have matchJacobian : M = fderiv ℝ (U i t) := by
    have cut (x : Space) :
        derivWithin (fun s => velocityJacobian X (s,x)-1) = derivWithin (fun s => velocityJacobian X (s,x)) :=
      derivWithin_sub_const_fun 1
    fin_cases i
    · change (fun x => velocityJacobian X (t,x)-1) = fderiv ℝ (fun x => X (t,x)-x)
      exact (fderiv_displacement_eq ((slice smooth t).differentiable (by simp))).symm
    · funext x
      change iteratedDerivWithin 1 (fun s => velocityJacobian X (s,x)-1) I t =
        fderiv ℝ (fun y => iteratedDerivWithin 1 (fun s => X (s,y)) I t-0) x
      simp only [iteratedDerivWithin_one,cut,sub_zero]
      exact (commute t x).1
    · funext x
      change iteratedDerivWithin 2 (fun s => velocityJacobian X (s,x)-1) I t =
        fderiv ℝ (fun y => iteratedDerivWithin 2 (fun s => X (s,y)) I t-0) x
      simp only [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one,cut,sub_zero]
      exact (commute t x).2
  have pay : H*weight (m+1) A K ≤ budget :=
    (mul_le_mul_of_nonneg_left (shift A K hA hK m) (zero_le_one.trans hH)).trans_eq
      (by dsimp only [budget]; ring)
  obtain ⟨mem,size,pt⟩ := weighted_spatial_gradient_jet (diff i t) m (data i t (m+1))
  have jetEq : F = iteratedFDeriv ℝ m (fderiv ℝ (U i t)) :=
    congrArg (iteratedFDeriv ℝ m) matchJacobian
  rw [jetEq]
  exact ⟨mem,size.trans pay,fun x => (pt x).trans pay⟩

end ChaplyginBlowup.Seed
