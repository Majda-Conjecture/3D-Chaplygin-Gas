import ChaplyginBlowup.LagrangianMassSpatial
import ChaplyginBlowup.JacobiKinematics
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! Identities between the actual coefficient operators on the Jacobi time graph. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.TimeSobolev

/-- The spatial slice representation persists under Bochner multiplication. -/
theorem actsAsSlabCoefficient_of_timeAction {T : ℝ}
    {A : Acoustic.SpaceTime → Space →L[ℝ] Space} {P : ℝ → SpatialL2 →L[ℝ] SpatialL2}
    {M : SlabEndomorphism T}
    (hM : ∀ u : TimeL2 T SpatialL2, (M u : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => P t (u t))
    (hP : ∀ t ∈ Icc 0 T, ∀ f : SpatialL2, ∀ᵐ a ∂(volume : Measure Space),
      P t f a = A (t,a) (f a)) : ActsAsSlabCoefficient M A := by
  intro u
  filter_upwards [hM u, ae_restrict_mem measurableSet_Ioc] with t ht hTime
  rw [ht]
  exact hP t (Ioc_subset_Icc_self hTime) (u t)

end ChaplyginBlowup.TimeSobolev

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1800000 in
/-- Time differentiation of the mass-normalised displacement includes the
half residual and preserves both zero endpoint traces. -/
theorem massNormalisedGraph_mem_H10 {T : ℝ} (hT : 0 < T) {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} (m : MassSpatialFamily T X v ρ)
    (M Γ : SlabEndomorphism T)
    (hM : ∀ u : TimeL2 T SpatialL2, (M u : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => m.normalise t (u t))
    (hΓ : ∀ u : TimeL2 T SpatialL2, (Γ u : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => m.halfResidual t (u t))
    {w : Graph T SpatialL2} (hw : w ∈ H10 (E := SpatialL2) T) :
    WithLp.toLp 2 (M w.fst, M w.snd - Γ (M w.fst)) ∈ H10 (E := SpatialL2) T := by
  let D (t : ℝ) := -(m.halfResidual t * m.normalise t)
  let N := -(Γ.comp M)
  have hD : ContinuousOn D (Icc 0 T) := (m.halfResidual_continuous.mul m.normalise_continuous).neg
  have hN (u : TimeL2 T SpatialL2) :
      (N u : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => D t (u t) := by
    filter_upwards [hΓ (M u), hM u, Lp.coeFn_neg (Γ (M u))] with t ht ht' hn
    change (-(Γ (M u))) t = -(Γ (M u) t) at hn
    change (-(Γ (M u))) t = -(m.halfResidual t (m.normalise t (u t)))
    rw [hn, ht, ht']
  have h := timeOperatorProductGraph_mem_H10 hT m.normalise D m.normalise_continuous hD
    m.normalise_derivative M N hM hN hw
  have he : timeOperatorProductGraph M N w = WithLp.toLp 2 (M w.fst, M w.snd - Γ (M w.fst)) := by
    change WithLp.toLp 2 (M w.fst, -(Γ (M w.fst)) + M w.snd) = _
    rw [sub_eq_add_neg, add_comm]
  rwa [he] at h

theorem halfMassResidual_slab_adjoint {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    {Γ : SlabEndomorphism T} (hΓ : ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ)) :
    Γ.adjoint = Γ := by
  apply slabCoefficient_adjoint_eq hΓ
  refine slabCoefficient_congr (Eventually.of_forall fun t => Eventually.of_forall fun a => ?_) hΓ
  let s := relativeMassResidual ρ v (flowLift X (t,a)) / 2
  change (s • (1 : Space →L[ℝ] Space)) = (s • (1 : Space →L[ℝ] Space)).adjoint
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left]
  simp only [smul_apply, one_apply_eq_self, real_inner_smul_left, real_inner_smul_right]

theorem halfMassResidual_slab_commutes {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    {Γ J : SlabEndomorphism T} (hΓ : ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X)) (u : TimeL2 T SpatialL2) :
    J (Γ u) = Γ (J u) := by
  have hEq : J.comp Γ = Γ.comp J := by
    apply slabCoefficient_unique (slabCoefficient_comp hJ hΓ)
    refine slabCoefficient_congr (Eventually.of_forall fun t => Eventually.of_forall fun a => ?_)
      (slabCoefficient_comp hΓ hJ)
    apply ContinuousLinearMap.ext
    intro x
    simp only [halfMassResidualCoefficient, mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_smul]
  exact DFunLike.congr_fun hEq u

theorem slabJacobiCurvature_eq_of_contDiffTwo {T : ℝ} {O U : Set SpaceTime} (hU : IsOpen U) {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {K Γ J J' : SlabEndomorphism T}
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hΓ : ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hJ' : ActsAsSlabCoefficient J' (materialDerivative v (velocityJacobian v) ∘ flowLift X))
    (u : TimeL2 T SpatialL2) :
    K u = Γ (J u) + Γ (J u) - (J' u + J (J u)) := by
  have h1 := slabCoefficient_comp hΓ hJ
  have h2 := slabCoefficient_add hJ' (slabCoefficient_comp hJ hJ)
  have h3 := slabCoefficient_sub (slabCoefficient_add h1 h1) h2
  have hEq : K = Γ.comp J + Γ.comp J - (J' + J.comp J) := by
    apply slabCoefficient_unique hK
    apply slabCoefficient_congr _ h3
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    filter_upwards with a
    have hz : (t,a) ∈ Icc 0 T ×ˢ (univ : Set Space) := ⟨Ioc_subset_Icc_self ht, mem_univ a⟩
    have hy := hmap (hSlab hz)
    simp only [Function.comp_apply]
    rw [jacobiCurvature_eq_materialDerivative_of_contDiffTwo hU hv hρ
      (fun y hy => (hρpos y hy).ne') hy]
    apply ContinuousLinearMap.ext
    intro x
    simp only [halfMassResidualCoefficient, mul_apply_eq_comp, add_apply, sub_apply,
      smul_apply, one_apply_eq_self, ← add_smul, add_halves]
  exact DFunLike.congr_fun hEq u

theorem slabJacobiCurvature_eq {T : ℝ} {O U : Set SpaceTime} (hU : IsOpen U) {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {K Γ J J' : SlabEndomorphism T}
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hΓ : ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hJ' : ActsAsSlabCoefficient J' (materialDerivative v (velocityJacobian v) ∘ flowLift X))
    (u : TimeL2 T SpatialL2) :
    K u = Γ (J u) + Γ (J u) - (J' u + J (J u)) :=
  slabJacobiCurvature_eq_of_contDiffTwo hU
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hρpos hmap hSlab hK hΓ hJ hJ' u

end ChaplyginBlowup.Acoustic
