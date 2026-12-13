import ChaplyginBlowup.SpatialWeakTransportTest
import ChaplyginBlowup.LagrangianWeakPiola
import ChaplyginBlowup.SpatialCoefficientStrongLimit

/-! The same weak gradient transforms under the actual change to particle
labels. The inverse cofactor supplies the divergence-free test field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace Matrix

namespace ChaplyginBlowup

open VectorPotential

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private theorem spatial_jacobian_det_eq {X : Space → Space} {x : Space}
    (h : DifferentiableAt ℝ X x) :
    (Piola.jacobian X x).det = (fderiv ℝ X x).det := by
  rw [Piola.jacobian_eq_matrix h,LinearMap.det_toMatrix]

private theorem spatial_det_contDiff {X : Space → Space} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun x => (fderiv ℝ X x).det) := by
  have h (i j : Fin 3) : ContDiff ℝ ∞ (fun x => Piola.jacobian X x i j) := by
    let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have g : ContDiff ℝ ∞ (fun x => X x i) := by
      change ContDiff ℝ ∞ (P ∘ X)
      exact P.contDiff.comp hX
    exact (g.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDet : ContDiff ℝ ∞ (fun x => (Piola.jacobian X x).det) := by
    simp only [Matrix.det_fin_three]
    exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub
      (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
      (((h 0 1).mul (h 1 0)).mul (h 2 2))).add
      (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
      (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub
      (((h 0 2).mul (h 1 1)).mul (h 2 0))
  have hEq : (fun x => (Piola.jacobian X x).det) = fun x => (fderiv ℝ X x).det :=
    funext fun x => spatial_jacobian_det_eq (hX.differentiable (by simp) x)
  exact hEq ▸ hDet

private theorem integral_spatial_change {X : Space ≃ₜ Space}
    (hX : ContDiff ℝ ∞ (X : Space → Space))
    (hJ : ∀ x, 0 < (fderiv ℝ (X : Space → Space) x).det) (f : Space → ℝ) :
    (∫ a, f a) = ∫ x, (fderiv ℝ (X : Space → Space) x).det*f (X x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure Space))
    (s := univ) MeasurableSet.univ
    (fun x _ => ((hX.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt)
    X.injective.injOn f
  simpa only [Set.image_univ,X.surjective.range_eq,Measure.restrict_univ,
    abs_of_pos (hJ _),smul_eq_mul] using h

set_option maxHeartbeats 15500000 in
theorem isSpatialWeakDerivative_pullback (X : Space ≃ₜ Space)
    (hX : ContDiff ℝ ∞ (X : Space → Space))
    (hY : ContDiff ℝ ∞ (X.symm : Space → Space))
    (hJ : ∀ x, 0 < (fderiv ℝ (X.symm : Space → Space) x).det)
    (e : Space) (u : HilbertSpatialL2 K) (d : Fin 3 → HilbertSpatialL2 K)
    (hd : ∀ i, IsSpatialWeakDerivative (axis i) u (d i))
    (U V : HilbertSpatialL2 K)
    (hU : (U : Space → K) =ᵐ[volume] fun a => u (X a))
    (hV : (V : Space → K) =ᵐ[volume]
      fun a => ∑ i : Fin 3, ((fderiv ℝ (X : Space → Space) a) e i) • d i (X a)) :
    IsSpatialWeakDerivative e U V := by
  let Y := X.symm
  let j (x : Space) := (fderiv ℝ (Y : Space → Space) x).det
  let B := Piola.adjugatePull (Y : Space → Space) (fun _ => e)
  have hXd := hX.differentiable (by simp)
  have hYd := hY.differentiable (by simp)
  have hChain (x : Space) :
      (fderiv ℝ (X : Space → Space) (Y x)).comp (fderiv ℝ (Y : Space → Space) x) =
        ContinuousLinearMap.id ℝ Space := by
    have h := ((hXd (Y x)).hasFDerivAt.comp x (hYd x).hasFDerivAt).fderiv
    have he : (X : Space → Space) ∘ Y = id := funext X.apply_symm_apply
    rw [he,fderiv_id] at h
    exact h.symm
  have hB (x : Space) : B x = j x • fderiv ℝ (X : Space → Space) (Y x) e := by
    have h := congrArg (fderiv ℝ (X : Space → Space) (Y x))
      (Piola.restore_adjugate (hYd x) (fun _ => e))
    change ((fderiv ℝ (X : Space → Space) (Y x)).comp (fderiv ℝ (Y : Space → Space) x)) (B x) =
      fderiv ℝ (X : Space → Space) (Y x) ((Piola.jacobian (Y : Space → Space) x).det • e) at h
    have hDet : (Piola.jacobian (Y : Space → Space) x).det = j x :=
      spatial_jacobian_det_eq (X := (Y : Space → Space)) (hYd x)
    simpa only [hChain,id_apply,map_smul,hDet] using h
  have hBc : ContDiff ℝ ∞ B := by
    let C (x : Space) := fderiv ℝ (X : Space → Space) (Y x) e
    have hC : ContDiff ℝ ∞ C :=
      (((hX.fderiv_right (m := ∞) (by simp)).comp hY).clm_apply contDiff_const)
    rw [show B = fun x => j x • C x from funext hB]
    exact (spatial_det_contDiff hY).smul hC
  have hBdiv (x : Space) : divergence B x = 0 := by
    have hY₂ : ContDiff ℝ 2 (Y : Space → Space) :=
      hY.of_le (show (2 : ℕ∞ω) ≤ ∞ from by decide)
    simpa [B,divergence] using Piola.adjugate_piola hY₂ x
      (differentiableAt_const (E := Space) e)
  intro φ
  let ψ : SpatialTest K :=
    ⟨(φ : Space → K) ∘ Y,φ.contDiff.comp hY,
      φ.hasCompactSupport.comp_homeomorph Y,fun _ _ => trivial⟩
  let dφ : SpatialTest K := TestFunction.lineDerivCLM ℝ e φ
  have hdφ (a : Space) : dφ a = fderiv ℝ (φ : Space → K) a e := by
    exact (TestFunction.lineDerivCLM_apply_of_le (f := φ) (v := e) (x := a) (by simp)).trans
      (φ.contDiff.differentiable (by simp) a).lineDeriv_eq_fderiv
  have hdψ (x : Space) : fderiv ℝ (ψ : Space → K) x (B x) = j x • dφ (Y x) := by
    have he := ((φ.contDiff.differentiable (by simp) (Y x)).hasFDerivAt.comp x
      (hYd x).hasFDerivAt).fderiv
    change fderiv ℝ ((φ : Space → K) ∘ Y) x (B x) = _
    rw [he,comp_apply,show fderiv ℝ (Y : Space → Space) x (B x) = j x • e from
      (Piola.restore_adjugate (hYd x) (fun _ => e)).trans
        (by rw [spatial_jacobian_det_eq (hYd x)]),map_smul,hdφ]
  have hLeft : ⟪V,spatialTestL2 φ⟫ = ∫ x, ⟪∑ i : Fin 3, B x i • d i x,ψ x⟫ := by
    rw [L2.inner_def]
    calc
      _ = ∫ a, ⟪∑ i : Fin 3, ((fderiv ℝ (X : Space → Space) a) e i) • d i (X a),φ a⟫ :=
        integral_congr_ae (by
          filter_upwards [hV,spatialTestL2_ae φ] with a ha hφ
          rw [ha,hφ])
      _ = _ := by
        rw [integral_spatial_change hY hJ]
        apply integral_congr_ae
        filter_upwards with x
        have hψ (z : Space) : ψ z = φ (Y z) := rfl
        simp only [hψ,hB,Y,j,X.apply_symm_apply,PiLp.smul_apply,smul_eq_mul]
        rw [← real_inner_smul_left,Finset.smul_sum]
        simp only [smul_smul]
  have hRight : ⟪U,spatialTestL2 dφ⟫ = ∫ x, ⟪u x,fderiv ℝ (ψ : Space → K) x (B x)⟫ := by
    rw [L2.inner_def]
    calc
      _ = ∫ a, ⟪u (X a),dφ a⟫ := integral_congr_ae (by
        filter_upwards [hU,spatialTestL2_ae dφ] with a ha hφ
        rw [ha,hφ])
      _ = _ := by
        rw [integral_spatial_change hY hJ]
        apply integral_congr_ae
        filter_upwards with x
        rw [hdψ,real_inner_smul_right]
        simp only [Y,X.apply_symm_apply,j]
  rw [hLeft,hRight]
  simpa only [hBdiv,zero_smul,add_zero] using weakSpatial_coordinateFlux_pairing u d hd hBc ψ

set_option maxHeartbeats 8500000 in
theorem exists_pullback_spatialWeakDerivative (X : Space ≃ₜ Space)
    (hX : ContDiff ℝ ∞ (X : Space → Space)) (hY : ContDiff ℝ ∞ (X.symm : Space → Space))
    (hJ : ∀ x, 0 < (fderiv ℝ (X.symm : Space → Space) x).det)
    (P : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (hP : ∀ u : HilbertSpatialL2 K, (P u : Space → K) =ᵐ[volume] fun x => u (X x))
    (e : Space) {M : ℝ} (hM : 0 ≤ M) (hDX : ∀ x, ‖fderiv ℝ (X : Space → Space) x e‖ ≤ M)
    (u : HilbertSpatialL2 K) (d : Fin 3 → HilbertSpatialL2 K)
    (hd : ∀ i, IsSpatialWeakDerivative (axis i) u (d i)) :
    ∃ V : HilbertSpatialL2 K, IsSpatialWeakDerivative e (P u) V ∧
      (V : Space → K) =ᵐ[volume] (fun x => ∑ i : Fin 3, (fderiv ℝ (X : Space → Space) x e i) • d i (X x)) ∧
      ‖V‖ ≤ (M*‖P‖)*(∑ i : Fin 3, ‖d i‖) := by
  let β (i : Fin 3) (x : Space) := fderiv ℝ (X : Space → Space) x e i
  let a (i : Fin 3) (x : Space) := β i x • ContinuousLinearMap.id ℝ K
  have hn (i : Fin 3) (x : Space) : ‖a i x‖ ≤ M := by
    have hβ : ‖β i x‖ ≤ M :=
      (PiLp.norm_apply_le (fderiv ℝ (X : Space → Space) x e) i).trans (hDX x)
    change ‖β i x • (ContinuousLinearMap.id ℝ K)‖ ≤ M
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_id_le (𝕜 := ℝ) (E := K))).trans hβ
  have hm (i : Fin 3) : MemLp (a i) ⊤ (volume : Measure Space) := by
    have hC : Continuous (fun x => fderiv ℝ (X : Space → Space) x e) :=
      (hX.continuous_fderiv (by simp)).clm_apply continuous_const
    let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have hβ : Continuous (β i) := by
      change Continuous (L ∘ (fun x => fderiv ℝ (X : Space → Space) x e))
      exact L.continuous.comp hC
    have hA : Continuous (a i) := hβ.smul continuous_const
    exact memLp_top_of_bound hA.aestronglyMeasurable M (Eventually.of_forall (hn i))
  let B (i : Fin 3) := spatialCoefficientL2 (hm i)
  let w (i : Fin 3) := B i (P (d i))
  let V := ∑ i : Fin 3,w i
  have hW (i : Fin 3) : (w i : Space → K) =ᵐ[volume] fun x => β i x • d i (X x) := by
    filter_upwards [spatialCoefficientL2_ae (hm i) (P (d i)),hP (d i)] with x h₁ h₂
    rw [show w i x = a i x (P (d i) x) from h₁,h₂]
    simp only [a,smul_apply,id_apply]
  have hV : (V : Space → K) =ᵐ[volume] (fun x => ∑ i : Fin 3, β i x • d i (X x)) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ w,ae_all_iff.2 hW] with x hx h
    rw [show V x = ∑ i : Fin 3,w i x from hx]
    simp only [h]
  refine ⟨V,isSpatialWeakDerivative_pullback X hX hY hJ e u d hd (P u) V (hP u) hV,hV,?_⟩
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hOp : ‖B i‖ ≤ M := spatialCoefficientL2_norm_le (hm i) hM (Eventually.of_forall (hn i))
  calc
    ‖w i‖ ≤ M*‖P (d i)‖ := (B i).le_of_opNorm_le hOp _
    _ ≤ M*(‖P‖*‖d i‖) := mul_le_mul_of_nonneg_left (P.le_opNorm _) hM
    _ = _ := (mul_assoc _ _ _).symm

end ChaplyginBlowup
