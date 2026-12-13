import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.ClosedParticleFlowReflection

/-! The central particle of an odd old layer is stationary. A compact ball
containing its path supplies the spatial Lipschitz constant for uniqueness. -/
noncomputable section
open Set
open scoped ContDiff NNReal
open EulerPacketMovingFrame
namespace ChaplyginBlowup.Acoustic

theorem slow_center_matrix_of_odd_layer {μ z : ℝ} (hμ : 0 < μ) {n : ℕ}
    (old : ExactOuterLayer μ z n) {S : ℝ} (hS : 0 < S)
    (covered : S/μ < old.target+6*outerSlowWidth z n/μ)
    (X : SpaceTime → Space) :
    let I := Icc (0:ℝ) S
    let v (y : SpaceTime) := μ⁻¹ • old.flow.v (y.1/μ) y.2
    X (0,0) = 0 →
    (∀ s ∈ I, HasDerivWithinAt (fun t => X (t,0)) (v (s,X (s,0))) I s) →
    ∀ s ∈ I, X (s,0) = 0 ∧
      velocityJacobian v (flowLift X (s,0)) = μ⁻¹ • fderiv ℝ (old.flow.v (s/μ)) 0 := by
  intro I v initial ode
  let path (s : ℝ) := X (s,0)
  let m := I ×ˢ (univ : Set Space)
  have inside {s : ℝ} (hs : s ∈ I) : s/μ ∈ Ico 0 (old.target+6*outerSlowWidth z n/μ) :=
    ⟨div_nonneg hs.1 hμ.le,(div_le_div_of_nonneg_right hs.2 hμ.le).trans_lt covered⟩
  have smooth : ContDiffOn ℝ ∞ v m := by
    have comp : ContDiffOn ℝ ∞ (fun y : SpaceTime => old.flow.v (y.1/μ) y.2) m :=
      old.solves.smoothV.comp (f := fun y : SpaceTime => (y.1/μ,y.2))
        ((contDiff_fst.div_const μ).prodMk contDiff_snd).contDiffOn
        (fun y hy => ⟨inside hy.1,mem_univ _⟩)
    exact (contDiffOn_const (c := μ⁻¹)).smul comp
  have smoothX {s : ℝ} (hs : s ∈ I) : ContDiff ℝ ∞ (fun x : Space => v (s,x)) :=
    smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨hs,mem_univ x⟩)
  have jac : ContinuousOn (velocityJacobian v) m :=
    (closedSlab_spatialJacobian_time_derivative hS smooth).1.continuousOn
  have pathC : ContinuousOn path I := fun t ht => (ode t ht).continuousWithinAt
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn pathC
  let ball := Metric.closedBall (0:Space) (max R 0)
  have bounded {s : ℝ} (hs : s ∈ I) : path s ∈ ball := by
    simpa only [ball,Metric.mem_closedBall,dist_zero_right] using (hR s hs).trans (le_max_left _ _)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:Space) (max R 0))).exists_bound_of_continuousOn
    (jac.mono (Set.prod_mono (Subset.rfl : I ⊆ I) (subset_univ ball)))
  let K : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  have lip (s : ℝ) (hs : s ∈ I) : LipschitzOnWith K (fun x : Space => v (s,x)) ball :=
    (convex_closedBall (0:Space) (max R 0)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (smoothX hs).differentiable (by simp) x)
      (fun x hx => (show ‖velocityJacobian v (s,x)‖ ≤ max C 0 from
        (hC (s,x) ⟨hs,hx⟩).trans (le_max_left _ _)))
  have zero (s : ℝ) (hs : s ∈ I) : v (s,0) = 0 := by
    have odd := old.odd (s/μ) (inside hs) 0
    rw [neg_zero] at odd
    have twice : (2:ℝ) • old.flow.v (s/μ) 0 = 0 := by
      rw [two_smul]; nth_rw 1 [odd]; exact neg_add_cancel _
    simp only [v,(smul_eq_zero.mp twice).resolve_left two_ne_zero,smul_zero]
  have center : EqOn path (fun _ => (0:Space)) I := by
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => ball) (v := fun t x => v (t,x))
      (fun t ht => lip t (Ico_subset_Icc_self ht)) pathC
    · exact fun t ht => (ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    · exact fun t ht => bounded (Ico_subset_Icc_self ht)
    · exact continuousOn_const
    · intro t ht
      rw [zero t (Ico_subset_Icc_self ht)]
      exact (hasDerivWithinAt_const t _ (0:Space))
    · exact fun _ _ => Metric.mem_closedBall_self (le_max_right _ _)
    · exact initial
  intro s hs
  have origin := center hs
  change X (s,0) = 0 at origin
  refine ⟨origin,?_⟩
  change fderiv ℝ (fun x => μ⁻¹ • old.flow.v (s/μ) x) (X (s,0)) = _
  have slice : ContDiff ℝ ∞ (old.flow.v (s/μ)) := old.solves.smoothV.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x => ⟨inside hs,mem_univ x⟩)
  rw [origin,fderiv_fun_const_smul (slice.differentiable (by simp) 0)]

end ChaplyginBlowup.Acoustic
