import ChaplyginBlowup.FiniteFlowJacobianSlabWords
import ChaplyginBlowup.JacobiFiniteSpatialCoefficientWords

/-! Spatial coefficient words of the actual first flow Jacobian. Only their
first joint derivative is used when taking spatial difference quotients. -/

noncomputable section

open Set ContinuousLinearMap Finset
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 8000000 in
theorem orderedSpatialWords_of_sliceJets {T : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
    (hXs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => f (t,x)))
    (hJ : ∀ n, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => f (z.1,x)) z.2) (slabInterior T)) :
    ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) f)
      (slabInterior T) := by
  let O := slabInterior T
  let F (l : List Space) (z : SpaceTime) := orderedDerivative l (fun x => f (z.1,x)) z.2
  have hF (l : List Space) : ContDiffOn ℝ 1 (F l) O := by
    let L : (Space [×l.length]→L[ℝ] E) →L[ℝ] E :=
      (ContinuousLinearMap.id ℝ (Space [×l.length]→L[ℝ] E)).flipMultilinear l.get
    apply (L.contDiff.comp_contDiffOn (hJ l.length)).congr
    intro z hz
    have he := iteratedFDeriv_apply_directionWord l.length l.get (hXs z.1 hz.1) z.2
    rw [List.ofFn_get] at he
    exact he.symm
  have hW (l : List Space) : EqOn (orderedDerivative (spacetimeSpatialWord l) f) (F l) O := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons e l ih =>
      intro z hz
      have hd : DifferentiableAt ℝ (F l) (z.1,z.2) :=
        ((hF l).contDiffAt (O.isOpen.mem_nhds hz)).differentiableAt one_ne_zero
      have hEmbed : HasFDerivAt (fun x : Space => (z.1,x)) (inr ℝ ℝ Space) z.2 :=
        hasFDerivAt_prodMk_right z.1 z.2
      have h := hd.hasFDerivAt.comp z.2 hEmbed
      change HasFDerivAt (fun x => orderedDerivative l (fun a => f (z.1,a)) x)
        ((fderiv ℝ (F l) z).comp (inr ℝ ℝ Space)) z.2 at h
      change directional (0,e) (orderedDerivative (spacetimeSpatialWord l) f) z =
        directional e (orderedDerivative l (fun x => f (z.1,x))) z.2
      rw [directional_congr O.isOpen (0,e) ih hz,directional,directional,h.fderiv] <;> rfl
  intro l
  exact (hF l).congr (hW l)

set_option maxHeartbeats 8500000 in
theorem finite_coordinate_jacobian_slab_bounds_of_sliceJets {T : ℝ}
    {X : SpaceTime → Space} {n : ℕ} (hn : 1 ≤ n) {L : ℝ}
    (hXs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hJ : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => X (z.1,x)) z.2) (slabInterior T))
    (hBound : ∀ t ∈ Ioo 0 T, ∀ k, 1 ≤ k → k ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y : Space => X (t,y)) x‖ ≤ L^k) :
    let A (e : Space) (i : Fin 3) (z : SpaceTime) :=
      ((velocityJacobian X z) e i) • ContinuousLinearMap.id ℝ Space
    let D (e : Space) (i : Fin 3) (l : List Space) := orderedDerivative (spacetimeSpatialWord l) (A e i)
    (∀ e i l, ContDiffOn ℝ 1 (D e i l) (slabInterior T)) ∧
      (∀ e i (l : List Space), l.length ≤ n-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
        ‖D e i l z‖ ≤ M) ∧
      ∀ e i (l : List Space), l.length < n-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
        ‖(fderiv ℝ (D e i l) z).comp (inr ℝ ℝ Space)‖ ≤ M := by
  intro A D
  let O := slabInterior T
  let J := velocityJacobian X
  have hJs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun x => J (t,x)) :=
    (hXs t ht).fderiv_right (by simp)
  have hJet (k : ℕ) : ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => J (z.1,x)) z.2) O := by
    let C := continuousMultilinearCurryRightEquiv' ℝ k Space Space
    apply (C.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hJ (k+1))).congr
    intro z _
    change iteratedFDeriv ℝ k (fderiv ℝ (fun x => X (z.1,x))) z.2 =
      C (iteratedFDeriv ℝ (k+1) (fun x => X (z.1,x)) z.2)
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, C.apply_symm_apply]
  have hWords := orderedSpatialWords_of_sliceJets hJs hJet
  let P (e : Space) (i : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space e)).smulRight
      (ContinuousLinearMap.id ℝ Space)
  have hReg (e : Space) (i : Fin 3) (l : List Space) :
      ContDiffOn ℝ 1 (D e i l) O := by
    exact ((P e i).contDiff.comp_contDiffOn (hWords l)).congr
      (orderedSpatialWord_map_of_C1 isOpen_Ioo (P e i) hWords l)
  have hCap (e : Space) (i : Fin 3) (l : List Space) (hl : l.length ≤ n-1) :
      ∃ M : ℝ≥0, ∀ z ∈ (O : Set SpaceTime), ‖D e i l z‖ ≤ M := by
    let B := L^(l.length+1)*(∏ i : Fin l.length, ‖l.get i‖)
    let C := ‖P e i‖
    have hC : 0 ≤ C := norm_nonneg (P e i)
    refine ⟨⟨C*max B 0,mul_nonneg hC (le_max_right B 0)⟩,fun z hz => ?_⟩
    have hA (z : SpaceTime) (hz : z ∈ O) :
        D e i l z = P e i (orderedDerivative (spacetimeSpatialWord l) J z) :=
      orderedSpatialWord_map_of_C1 isOpen_Ioo (P e i) hWords l hz
    have he := congrFun (orderedSpatialWord_slice_of_C1 isOpen_Ioo hWords l z.1 hz.1) z.2
    rw [hA z hz,he]
    apply ((P e i).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply le_trans _ (le_max_left _ _)
    have heq := iteratedFDeriv_apply_directionWord l.length l.get (hJs z.1 hz.1) z.2
    rw [List.ofFn_get] at heq
    rw [← heq]
    apply ((iteratedFDeriv ℝ l.length (fun x => J (z.1,x)) z.2).le_opNorm l.get).trans
    change ‖iteratedFDeriv ℝ l.length (fderiv ℝ (fun x => X (z.1,x))) z.2‖ *
      (∏ j : Fin l.length, ‖l.get j‖) ≤ B
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_right (hBound z.1 hz.1 (l.length+1) (by omega) (by omega) z.2)
      (Finset.prod_nonneg fun j _ => norm_nonneg (l.get j))
  refine ⟨hReg,hCap,?_⟩
  intro e i l hl
  choose M hM using fun k : Fin 3 => hCap e i (axis k::l) (by simp only [List.length_cons]; omega)
  refine ⟨∑ k, M k,fun z hz => ?_⟩
  apply (opNorm_le_sum_axis _).trans
  rw [NNReal.coe_sum]
  apply Finset.sum_le_sum
  intro k _
  change ‖D e i (axis k::l) z‖ ≤ M k
  exact hM k z hz

end ChaplyginBlowup.Acoustic
