import ChaplyginBlowup.AcousticPhysicalEnergy

/-! The weak vector equation is the gradient of the actual scalar flux.
The argument uses the constraint on the solution and only differentiates
its genuine spatial mollifications. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace Topology ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 6800000 in
theorem acousticVectorAdjoint_pair {T : ℝ} (S : SymmetricSlabCoefficients T AcousticFibre)
    {t : ℝ} (ht : t ∈ Icc 0 T) {c : Space → ℝ} {v : Space → Space}
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    (hP : ∀ i, S.principal t i = fun a => acousticPrincipal (axis i) (c a) (v a))
    (hQ : MemLp (fun x => acousticLower (divergence v x) (gradient c x) (fderiv ℝ v x)) ∞
      (volume : Measure Space))
    (hS : S.lower t = spatialCoefficientL2 hQ)
    (hA : MemLp (fun x => acousticPotentialCoefficient (c x) (v x)) ∞ (volume : Measure Space))
    (hReg : ContDiff ℝ 1 (fun x => acousticPotentialCoefficient (c x) (v x)))
    {D : ℝ} (hD : 0 ≤ D)
    (hB : ∀ x, ‖fderiv ℝ (fun y => acousticPotentialCoefficient (c y) (v y)) x‖ ≤ D)
    {u : EnergySpace} (hu : u ∈ AcousticGradientConstraint)
    {w : SpatialL2} {dw : Fin 3 → SpatialL2}
    (hw : ∀ i, IsSpatialWeakDerivative (axis i) w (dw i)) :
    ⟪u,S.onSobolevTest ⊤ t (acousticVectorInsert w) (fun i => acousticVectorInsert (dw i))⟫ =
      -⟪acousticScalarL2 (spatialCoefficientL2 hA u),∑ i, spatialComponent i (dw i)⟫ := by
  let J (n : ℕ) := spatialMollifier n u
  let A := spatialCoefficientL2 hA
  let A' (i : Fin 3) := spatialCoefficientL2 (memLp_spatialCoefficientDerivative hReg hB (axis i))
  let M := S.onSobolevTest ⊤ t (acousticVectorInsert w) (fun i => acousticVectorInsert (dw i))
  let H := ∑ i, spatialComponent i (dw i)
  have hPmem (i : Fin 3) : MemLp (fun x => acousticPrincipal (axis i) (c x) (v x)) ∞
      (volume : Measure Space) := hP i ▸ S.principalMemLp t i
  have hPr (i : Fin 3) : S.principalOperator t i = spatialCoefficientL2 (hPmem i) := by
    unfold SymmetricSlabCoefficients.principalOperator
    congr 1
    exact hP i
  have hW' (i : Fin 3) : IsSpatialWeakDerivative (axis i) (acousticVectorInsert w) (acousticVectorInsert (dw i)) :=
    (hw i).compLpL (energyPairMap.comp (inr ℝ ℝ Space))
  have hEq (n : ℕ) : ⟪J n,M⟫ = -⟪acousticScalarL2 (A (J n)),H⟫ := by
    let du (i : Fin 3) := spatialMollifierDerivative n (axis i) u
    have hDu (i : Fin 3) : IsSpatialWeakDerivative (axis i) (J n) (du i) :=
      spatialMollifier_hasWeakDerivative n (axis i) u
    have hU : J n ∈ AcousticGradientConstraint := by
      simpa only [AcousticGradientConstraint.starProjection_eq_self_iff.2 hu] using
        projectedSpatialMollifier_mem n AcousticGradientConstraint acousticGradientProjection_translate u
    have hs : acousticScalarL2 (acousticVectorInsert w) = 0 := by
      simpa only [map_zero,zero_add] using acousticScalarL2_insert 0 w
    have hv' : acousticVectorL2 (acousticVectorInsert w) = w := by
      simpa only [map_zero,zero_add] using acousticVectorL2_insert 0 w
    change ⟪J n,S.onSobolevTest ⊤ t (acousticVectorInsert w) (fun i => acousticVectorInsert (dw i))⟫ = _
    rw [S.inner_generator_eq ⊤ ht (Submodule.mem_top) du _ hDu hW',acoustic_inner_split,
      hs,hv',inner_zero_right,zero_add,hS]
    simp only [hPr]
    rw [acousticGenerator_vector_eq_weak_gradient hc hv hPmem hQ hA hReg hB hU hDu]
    rw [sum_inner,inner_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [spatialAxisInsert_inner]
    have hp := ((hDu i).coefficient hA hReg hD hB).compLpL (WithLp.fstL 2 ℝ ℝ Space)
    have hd := (hw i).compLpL (EuclideanSpace.proj i)
    change IsSpatialWeakDerivative (axis i) (acousticScalarL2 (A (J n)))
      (acousticScalarL2 (A (du i) + A' i (J n))) at hp
    change IsSpatialWeakDerivative (axis i) (spatialComponent i w) (spatialComponent i (dw i)) at hd
    exact hp.inner_parts hd
  have hJ : Tendsto J atTop (𝓝 u) := spatialMollifier_tendsto u
  have hM : Tendsto (fun n => ⟪J n,M⟫) atTop (𝓝 ⟪u,M⟫) :=
    ((continuous_id.inner continuous_const).tendsto u).comp hJ
  have hH : Tendsto (fun n => -⟪acousticScalarL2 (A (J n)),H⟫) atTop (𝓝 (-⟪acousticScalarL2 (A u),H⟫)) :=
    ((((acousticScalarL2.continuous.comp A.continuous).inner continuous_const).neg).tendsto u).comp hJ
  exact tendsto_nhds_unique hM (hH.congr' (Eventually.of_forall fun n => (hEq n).symm))

end ChaplyginBlowup.Acoustic
