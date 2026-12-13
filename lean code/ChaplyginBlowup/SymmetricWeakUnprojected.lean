import ChaplyginBlowup.SymmetricSlabWeakExistence
import ChaplyginBlowup.SpatialWeakTranslationOperator

/-! The projected energy construction satisfies the unprojected physical
equation when the original differential generator preserves its constraint. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

namespace SymmetricSlabCoefficients

variable {T : ℝ} (S : SymmetricSlabCoefficients T K)

theorem inner_generator_eq (W : Submodule ℝ L²) [CompleteSpace W]
    {t : ℝ} (ht : t ∈ Icc 0 T) {u φ : L²} (hu : u ∈ W)
    (du dφ : Fin 3 → L²) (huD : ∀ i, IsSpatialWeakDerivative (axis i) u (du i))
    (hφD : ∀ i, IsSpatialWeakDerivative (axis i) φ (dφ i)) :
    ⟪u,S.onSobolevTest W t φ dφ⟫ =
      ⟪(∑ i, S.principalOperator t i (du i)) + S.lower t u,φ⟫ := by
  rw [onSobolevTest,dif_pos ht,← W.inner_starProjection_left_eq_right,
    W.starProjection_eq_self_iff.2 hu]
  rw [inner_add_left,sum_inner,inner_add_right,inner_neg_right,inner_sum,adjoint_inner_right]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := (huD i).inner_parts
    ((hφD i).coefficient (S.principalMemLp t i) (S.principalSpatial t ht i)
      (S.derivativeBoundNonneg i) (S.principalDerivativeNorm t ht i))
  change ⟪du i,S.principalOperator t i φ⟫ =
    -⟪u,S.principalOperator t i (dφ i) + S.differentiatedPrincipal t ht i φ⟫ at h
  unfold principalOperator at h ⊢
  rw [spatialCoefficientL2_symmetric (S.principalMemLp t i)
    (Eventually.of_forall (S.principalSymmetric t ht i))] at h
  exact h.symm

private theorem inner_onSobolevTest_project (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hG : ∀ u ∈ W, ∀ du : Fin 3 → L², (∀ i, IsSpatialWeakDerivative (axis i) u (du i)) →
      (∑ i, S.principalOperator t i (du i)) + S.lower t u ∈ W)
    {u φ : L²} (hu : u ∈ W) (dφ : Fin 3 → L²)
    (hφD : ∀ i, IsSpatialWeakDerivative (axis i) φ (dφ i)) :
    ⟪u,S.onSobolevTest W t (W.starProjection φ) (fun i => W.starProjection (dφ i))⟫ =
      ⟪u,S.onSobolevTest ⊤ t φ dφ⟫ := by
  let J (n : ℕ) := spatialMollifier n u
  let P := W.starProjection
  have hJW (n : ℕ) : J n ∈ W := by
    apply W.starProjection_eq_self_iff.1
    have he : P u = u := W.starProjection_eq_self_iff.2 hu
    change P (spatialMollifier n u) = spatialMollifier n u
    rw [spatialMollifier_map_commuting_translation n P hW u,he]
  let g := S.onSobolevTest W t (P φ) (fun i => P (dφ i))
  let b := S.onSobolevTest ⊤ t φ dφ
  have hEq (n : ℕ) : ⟪J n,g⟫ = ⟪J n,b⟫ := by
    let du (i : Fin 3) := spatialMollifierDerivative n (axis i) u
    have hDu (i : Fin 3) : IsSpatialWeakDerivative (axis i) (J n) (du i) :=
      spatialMollifier_hasWeakDerivative n (axis i) u
    have hφP (i : Fin 3) := (hφD i).map_commuting_translation P hW
    have hGW := hG (J n) (hJW n) du hDu
    change ⟪J n,S.onSobolevTest W t (P φ) (fun i => P (dφ i))⟫ =
      ⟪J n,S.onSobolevTest ⊤ t φ dφ⟫
    rw [S.inner_generator_eq W ht (hJW n) du _ hDu hφP,
      S.inner_generator_eq ⊤ ht (Submodule.mem_top) du dφ hDu hφD]
    change ⟪_,W.starProjection φ⟫ = _
    rw [← W.inner_starProjection_left_eq_right,W.starProjection_eq_self_iff.2 hGW]
  have hJ : Tendsto J atTop (𝓝 u) := spatialMollifier_tendsto u
  exact tendsto_nhds_unique (((continuous_id.inner continuous_const).tendsto _).comp hJ)
    ((((continuous_id.inner continuous_const).tendsto _).comp hJ).congr'
      (Eventually.of_forall fun n => (hEq n).symm))

private theorem inner_continuousTimeL2_project {W : Submodule ℝ L²} [CompleteSpace W]
    {y : TimeL2 T L²} (hy : y ∈ timeSubspace W T)
    {φ : ℝ → L²} (hφ : ContinuousOn φ (Icc 0 T)) :
    ⟪y,continuousTimeL2 (W.starProjection.continuous.comp_continuousOn hφ)⟫ =
      ⟪y,continuousTimeL2 hφ⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousTimeL2_ae (W.starProjection.continuous.comp_continuousOn hφ),
    continuousTimeL2_ae hφ,(mem_timeSubspace_iff W y).mp hy] with t ha hb ht
  rw [ha,hb]
  change ⟪y t,W.starProjection (φ t)⟫ = ⟪y t,φ t⟫
  rw [← W.inner_starProjection_left_eq_right,W.starProjection_eq_self_iff.2 ht]

set_option maxHeartbeats 7000000 in
/-- Projection may be removed from the weak system without differentiating
the limiting energy solution. Only its actual spatial mollifications are differentiated. -/
theorem IsWeakEvolution.unprojected {W : Submodule ℝ L²} [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (hG : ∀ t ∈ Icc 0 T, ∀ u ∈ W, ∀ du : Fin 3 → L²,
      (∀ i, IsSpatialWeakDerivative (axis i) u (du i)) →
      (∑ i, S.principalOperator t i (du i)) + S.lower t u ∈ W)
    {x : L²} (hx : x ∈ W) {F y : TimeL2 T L²} (hF : F ∈ timeSubspace W T)
    (hy : S.IsWeakEvolution W x F y) : S.IsWeakEvolution ⊤ x F y := by
  refine ⟨(mem_timeSubspace_iff (⊤ : Submodule ℝ L²) y).2
    (Eventually.of_forall fun _ => Submodule.mem_top),?_⟩
  intro φ φ' dφ hφ hφ' hφT _ hφD hφDC
  let P := W.starProjection
  have hφC : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  let Φ := fun t => P (φ t)
  let D := fun t => P (φ' t)
  let sD := fun t i => P (dφ t i)
  have hPC (f : ℝ → L²) (hf : ContinuousOn f (Icc 0 T)) : ContinuousOn (fun t => P (f t)) (Icc 0 T) :=
    P.continuous.comp_continuousOn hf
  have hΦD (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt Φ (D t) t :=
    P.hasFDerivAt.comp_hasDerivAt t (hφ t ht)
  obtain ⟨a,ha,he⟩ := hy.2 Φ D sD hΦD (hPC φ' hφ') (by rw [show Φ T = P (φ T) by rfl,hφT,map_zero])
    (fun t _ => W.starProjection_apply_mem (φ t))
    (fun t ht i => (hφD t ht i).map_commuting_translation P hW)
    (fun i => hPC (fun t => dφ t i) (hφDC i))
  let M (t : ℝ) := (∑ i, (S.principalBound i * ‖dφ t i‖ +
    (S.derivativeBound i * ‖axis i‖) * ‖φ t‖)) + S.lowerBound * ‖φ t‖
  have hMC : ContinuousOn M (Icc 0 T) :=
    (continuousOn_finsetSum _ fun i _ => ((hφDC i).norm.const_mul (S.principalBound i)).add
      (hφC.norm.const_mul (S.derivativeBound i * ‖axis i‖))).add (hφC.norm.const_mul S.lowerBound)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hMC
  let V : Submodule ℝ L² := ⊤
  have hV : ∀ d u, V.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (V.starProjection u) := by
    simp [V,Submodule.starProjection_top]
  have hAC (n : ℕ) : ContinuousOn (fun t => (S.regularised V n t).adjoint (φ t)) (Icc 0 T) :=
    continuousOn_adjoint_path (S.regularised_continuousOn V n) hφC
  have hLim (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun n => (S.regularised V n t).adjoint (φ t)) atTop (𝓝 (S.onSobolevTest V t (φ t) (dφ t))) :=
    S.tendsto_regularisedAdjoint V hV ht (Submodule.mem_top) (dφ t) (hφD t ht)
  obtain ⟨b,hb,_⟩ := exists_continuousTimeL2_limit_of_bounded hAC (C := max B 0)
    (fun n t ht => (S.regularisedAdjoint_norm_le V hV n ht (Submodule.mem_top) (dφ t)
      (hφD t ht)).trans ((le_abs_self (M t)).trans ((hB t ht).trans (le_max_left _ _)))) hLim
  have hI : ⟪y,a⟫ = ⟪y,b⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha,hb,(mem_timeSubspace_iff W y).mp hy.1,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
      with t hAt hBt hYt hIt
    have ht := Ioc_subset_Icc_self hIt
    rw [hAt,hBt]
    exact S.inner_onSobolevTest_project W hW ht (hG t ht) hYt (dφ t) (hφD t ht)
  have hTime : ⟪y,continuousTimeL2 (hPC φ' hφ')⟫ = ⟪y,continuousTimeL2 hφ'⟫ :=
    inner_continuousTimeL2_project hy.1 hφ'
  have hSource : ⟪F,continuousTimeL2 (f := Φ)
      (fun t ht => (hΦD t ht).continuousAt.continuousWithinAt)⟫ =
      ⟪F,continuousTimeL2 hφC⟫ := inner_continuousTimeL2_project hF hφC
  have hInitial : ⟪x,Φ 0⟫ = ⟪x,φ 0⟫ := by
    change ⟪x,W.starProjection (φ 0)⟫ = _
    rw [← W.inner_starProjection_left_eq_right,W.starProjection_eq_self_iff.2 hx]
  rw [hTime,hI,hSource,hInitial] at he
  exact ⟨b,hb,he⟩

end SymmetricSlabCoefficients

end ChaplyginBlowup
