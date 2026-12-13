import ChaplyginBlowup.ClosedParticleFlowReflection

/-! Interior parity extends to the two endpoint slices of the same
continuous coefficients and hence to the original particle flow. -/

noncomputable section

open Set
open scoped ContDiff NNReal
namespace ChaplyginBlowup.Acoustic

theorem eqOn_Icc_of_eqOn_Ioo_of_continuousOn {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (h : EqOn f g (Ioo 0 T)) : EqOn f g (Icc 0 T) := by
  have hc : closure (Ioo (0:ℝ) T) = Icc 0 T := closure_Ioo hT.ne
  have hD (t : ℝ) (ht : t ∈ closure (Ioo 0 T)) :
      ContinuousWithinAt (fun s => f s-g s) (Ioo 0 T) t :=
    ((hf.sub hg) t (hc ▸ ht)).mono Ioo_subset_Icc_self
  have hZ : EqOn (fun s => f s-g s) (fun _ => (0:E)) (Ioo 0 T) :=
    fun t ht => sub_eq_zero.mpr (h ht)
  exact fun t ht => sub_eq_zero.mp (ContinuousWithinAt.eqOn_const_closure hD hZ (hc.symm ▸ ht))

set_option maxHeartbeats 5500000 in
theorem closedParticleFlow_odd_of_joint_background {T : ℝ} (hT : 0 < T) {K : ℝ≥0}
    {O U : Set SpaceTime} (hO : IsOpen O)
    {v X Y : SpaceTime → Space}
    (hIO : Icc 0 T ×ˢ (univ : Set Space) ⊆ O) (hIU : Icc 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hX : ContDiffOn ℝ 2 X O) (hv : ContinuousOn v U)
    (hSpatial : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x => v (t,x)))
    (hKv : ∀ t ∈ Icc 0 T, ∀ x, ‖velocityJacobian v (t,x)‖ ≤ (K:ℝ))
    (hOdd : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hStart : ∀ x, X (0,x) = x)
    (hXY : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ x, X (t,-x) = -X (t,x) ∧ Y (t,-x) = -Y (t,x) := by
  have hC (x : Space) : ContinuousOn (fun t => v (t,x)) (Icc 0 T) :=
    hv.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hIU ⟨ht,mem_univ x⟩)
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : v (t,-x) = -v (t,x) :=
    eqOn_Icc_of_eqOn_Ioo_of_continuousOn hT (hC (-x)) (hC x).neg (fun s hs => hOdd s hs x) ht
  have hLip (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzWith K (fun x => v (t,x)) :=
    lipschitzWith_of_nnnorm_fderiv_le (hSpatial t ht) fun x => NNReal.coe_le_coe.mp (hKv t ht x)
  have hODE (t : Icc (0:ℝ) T) (x : Space) :
      HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) (Icc 0 T) (t:ℝ) := by
    have ht := hIO (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩)
    have hAt := (hX.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num : (2:WithTop ℕ∞) ≠ 0)
    have hDer := (hasDerivAt_timeSlice hAt).hasDerivWithinAt (s := Icc 0 T)
    rw [hFlow ht] at hDer
    exact hDer
  exact closedParticleFlow_odd_of_velocity_odd v X Y hLip hV hStart hODE hXY

end ChaplyginBlowup.Acoustic
