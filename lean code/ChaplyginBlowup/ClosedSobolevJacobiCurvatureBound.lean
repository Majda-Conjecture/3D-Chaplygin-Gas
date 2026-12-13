import ChaplyginBlowup.ClosedBackgroundPhysicalBudgets
import ChaplyginBlowup.PhysicalClosedSlabEssentialBounds

/-! The full Jacobi operator has a finite norm on the original slab.
Only its one-sided quadratic bound is used in the coercivity margin. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem materialDerivative_eq_time_add_spatial_of_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : SpaceTime → Space} {f : SpaceTime → E} {z : SpaceTime} (h : DifferentiableAt ℝ f z) :
    materialDerivative v f z = directional (1,0) f z + fderiv ℝ (fun y => f (z.1,y)) z.2 (v z) := by
  have hD : fderiv ℝ (fun y => f (z.1,y)) z.2 = (fderiv ℝ f z).comp (inr ℝ ℝ Space) :=
    (h.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  rw [hD]
  change fderiv ℝ f z (1,v z) = fderiv ℝ f z (1,0)+fderiv ℝ f z (0,v z)
  rw [← map_add,show ((1,0):SpaceTime)+(0,v z) = (1,v z) by simp]

/-- The spatial derivative of the material acceleration is bounded from
the actual velocity path and its first closed-time derivative. -/
theorem exists_velocityJacobian_materialAcceleration_cap {T : ℝ} (hT : 0 < T)
    {v : SpaceTime → Space} (Pv : ClosedBackgroundSobolevPath hT v 0)
    {O : Set SpaceTime} (hO : IsOpen O) (hv : ContDiffOn ℝ 2 v O)
    (hIO : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
      ‖velocityJacobian (materialDerivative v v) z‖ ≤ A := by
  obtain ⟨hVs,hRs,_,hW,hRW,_⟩ := Pv.physical_coefficients hO hv hIO
  let J := velocityJacobian v
  let acc (t : Icc (0:ℝ) T) (x : Space) :=
    directional (1,0) v (t,x)+J (t,x) (v (t,x))
  have hJs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => J (t,x)) := (hVs t).fderiv_right (by simp)
  have hPs (t : Icc (0:ℝ) T) := (hJs t).clm_apply (hVs t)
  have hP := ((hW 2).fderiv hVs).clm_apply (hW 1) hJs hVs
  have hZ : HasContinuousBoundedSpatialDerivativesTo 1 acc := (hRW 1).add hP hRs hPs
  have he (t : Icc (0:ℝ) T) : (fun x => materialDerivative v v (t,x)) = acc t := by
    funext x
    exact materialDerivative_eq_time_add_spatial_of_differentiableAt
      ((hv.contDiffAt (hO.mem_nhds (hIO ⟨t.property,mem_univ x⟩))).differentiableAt (by norm_num))
  have hActual : HasContinuousBoundedSpatialDerivativesTo 0
      (fun (t : Icc (0:ℝ) T) x => velocityJacobian (materialDerivative v v) (t,x)) := by
    have hId : (fun (t : Icc (0:ℝ) T) x => velocityJacobian (materialDerivative v v) (t,x)) =
        fun t => fderiv ℝ (acc t) := by
      funext t x
      simp only [velocityJacobian,he t]
    rw [hId]
    exact hZ.fderiv fun t => (hRs t).add (hPs t)
  exact ⟨_,lpNorm_nonneg,(hActual.norm_le_slab_lpNorm hT).2⟩

private theorem jacobiCurvature_norm_le_on {O : Set SpaceTime} (hO : IsOpen O)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (hρ : ContDiffOn ℝ 2 ρ O) (hv : ContDiffOn ℝ 2 v O)
    (hn : ∀ y ∈ O, ρ y ≠ 0) {z : SpaceTime} (hz : z ∈ O) {M V A : ℝ} (hM : 0 ≤ M)
    (hg : ‖relativeMassResidual ρ v z‖ ≤ M) (hj : ‖velocityJacobian v z‖ ≤ V)
    (ha : ‖velocityJacobian (materialDerivative v v) z‖ ≤ A) :
    ‖jacobiCurvature ρ v z‖ ≤ M*V+A := by
  have he := jacobiCurvature_eq_materialDerivative_of_two hO hρ hv hn hz
  rw [← velocityJacobian_materialDerivative_of_contDiffTwo hO hv hz] at he
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ha)
  rw [norm_smul]
  exact mul_le_mul hg hj (norm_nonneg _) hM

set_option maxHeartbeats 2000000 in
/-- A bound on the full curvature follows from the velocity path and the
actual mass residual. This bound is qualitative and is independent of
the one-sided curvature used in the energy inverse. -/
theorem exists_closed_sobolev_jacobiCurvature_cap {T : ℝ} (hT : 0 < T)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (Pv : ClosedBackgroundSobolevPath hT v 0)
    {O : Set SpaceTime} (hO : IsOpen O) (hρ : ContDiffOn ℝ 2 ρ O) (hv : ContDiffOn ℝ 2 v O)
    (hIO : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O) (hPos : ∀ z ∈ O, ρ z ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (hG : ∀ᵐ z ∂slabVolume T, ‖relativeMassResidual ρ v z‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v z‖ ≤ K := by
  obtain ⟨A,hA,hMat⟩ := exists_velocityJacobian_materialAcceleration_cap hT Pv hO hv hIO
  obtain ⟨hV,_,_,hW,_,_⟩ := Pv.physical_coefficients hO hv hIO
  have hJ : HasContinuousBoundedSpatialDerivativesTo 0
      (fun (t : Icc (0:ℝ) T) x => velocityJacobian v (t,x)) := (hW 1).fderiv hV
  let V := lpNorm (velocityJacobian v) ⊤ (slabVolume T)
  have hV₀ : 0 ≤ V := lpNorm_nonneg
  have hVelCap := (hJ.norm_le_slab_lpNorm (f := velocityJacobian v) hT).2
  have hSlab : ∀ᵐ z ∂slabVolume T, z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space) :=
    ae_slab_of_forall_interior (T := T) fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  exact ⟨M*V+A,add_nonneg (mul_nonneg hM hV₀) hA,
    (hG.and hSlab).mono fun z hz => jacobiCurvature_norm_le_on hO hρ hv hPos (hIO hz.2)
      hM hz.1 (hVelCap z hz.2) (hMat z hz.2)⟩

end ChaplyginBlowup.Acoustic
