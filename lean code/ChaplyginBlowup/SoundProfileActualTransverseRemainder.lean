import ChaplyginBlowup.SoundProfileActualTransverseSourceJets
import ChaplyginBlowup.SoundProfileRemainderWithLabelSupport
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ClosedSlabFlowRates
import ChaplyginBlowup.RayFromParticleFlow

/-! Form the transverse remainder after the genuine mean solve. Its
projected forcing agrees with the spatial expression estimated on the
same closed label cylinder. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic

open Angle Ray

set_option maxHeartbeats 10000000 in
theorem exists_closedProfileTransverseRemainder_of_splitProfiles {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) {O K : Set Space}
    (hO : IsOpen O) (hK : IsClosed K) {X Y v b : SpaceTime → Space} {c : SpaceTime → ℝ}
    {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v)
    (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let J := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := I ×ˢ (O ×ˢ (univ : Set ℝ))
    let pull (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,X (z.1,z.2.1)),z.2.2)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let V (j : ℕ) (z : SpaceTime × ℝ) := M j z.1+U j z
    let V₀ := Function.update V n (U n)
    let G := meanProfileIntegrandWithin S n b V
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(U n w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let F (w : SpaceTime × ℝ) := profileLinearized Z (V n) w+profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(V n w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S →
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ σ Ω →
    (∀ (t : I) x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ y ∈ O, ∀ (t : I), b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M j) S ∧ ContDiffOn ℝ ∞ (U j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => U j (z,θ)) p) →
    (∀ j ∈ Finset.Icc 1 n, ∀ (t : I) y, y ∉ K → ∀ θ, U j ((t,X (t,y)),θ) = 0) →
    (∀ z ∈ S, averageOf p (fun θ => U n (z,θ)) = 0) →
    (U n = fun w => (ell w • b w.1,σ w)) →
    (∀ z ∈ J, soundJetResidual (Z z) (fderiv ℝ (M n) z)+soundSpaceOperator (M n z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => F₀ (z,θ))) →
    ∃ R : SoundProfile, ContDiffOn ℝ ∞ R Ω ∧ EqOn R F (J ×ˢ univ) ∧
      (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) ∧
      (∀ (t : I) y, y ∉ K → ∀ θ, R ((t,X (t,y)),θ) = 0) ∧
      EqOn (fun z => -phaseTransverse (b (pull z).1) (R (pull z)).fst)
        (fun z => -phaseTransverse (b (pull z).1) (profileTransverseSpatialInput p v b c ell σ G (pull z))) D := by
  intro I S J Ω D pull Z V V₀ G F₀ F hX hY hv hc hb hell hσ hXY hPhase hU hOut hZero hLong hMean
  have hn₀ : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hV₀n : V₀ n = U n := Function.update_self _ _ _
  have hV₀lt (j : ℕ) (hj : j ≠ n) : V₀ j = V j := Function.update_of_ne hj _ _
  let M₀ := Function.update M n (fun _ => 0)
  have hM₀n : M₀ n = fun _ => 0 := Function.update_self _ _ _
  have hM₀lt (j : ℕ) (hj : j ≠ n) : M₀ j = M j := Function.update_of_ne hj _ _
  have hV₀ (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (V₀ j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V₀ j (z,θ)) p := by
    by_cases h : j = n
    · subst j
      rw [hV₀n]
      exact (hU n hn₀).2
    · rw [hV₀lt j h]
      refine ⟨((hU j hj).1.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).add (hU j hj).2.1,?_⟩
      intro z hz θ
      change M j z+U j (z,θ+p) = M j z+U j (z,θ)
      exact congrArg (M j z + ·) ((hU j hj).2.2 z hz θ)
  have hM₀ (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (M₀ j) S := by
    by_cases h : j = n
    · subst j
      rw [hM₀n]
      exact contDiffOn_const
    · rw [hM₀lt j h]
      exact (hU j hj).1
  have hOut₀ (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∉ K) (θ : ℝ) :
      V₀ j ((t,X (t,y)),θ) = M₀ j (t,X (t,y)) := by
    by_cases h : j = n
    · subst j
      rw [hV₀n,hM₀n]
      exact hOut n hj ⟨t,ht⟩ y hy θ
    · rw [hV₀lt j h,hM₀lt j h]
      change M j (t,X (t,y))+U j ((t,X (t,y)),θ) = M j (t,X (t,y))
      rw [hOut j hj ⟨t,ht⟩ y hy θ,add_zero]
  have hInv (t : ℝ) (ht : t ∈ I) (x : Space) := hXY ⟨t,ht⟩ x
  have hZ : ContDiffOn ℝ ∞ Z S := hv.prodMk hc
  obtain ⟨R,hR,hRead,hAng,hOff⟩ := exists_closedProfileSlabRemainder_with_oscillatoryLabelSupport
    hT hp hn hK Z (M n) b X Y V₀ M₀ hZ (hU n hn₀).1 hb hX.continuousOn hY.continuousOn hInv
    hV₀ hM₀ hOut₀ (fun z hz => by rw [hV₀n]; exact hZero z hz)
    (fun z hz => by simpa only [F₀,hV₀n] using hMean z hz)
  have hB (w : SpaceTime × ℝ) : M n w.1+V₀ n w = V n w := by rw [hV₀n]
  have hRead' : EqOn R F (J ×ˢ univ) := fun w hw => by
    have h := hRead hw
    simp only [hB] at h
    exact h
  have hNz (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∈ O) : b (t,X (t,y)) ≠ 0 := by
    rw [hPhase y hy ⟨t,ht⟩]
    intro hzero
    have h := transportedPhaseCovector_pairing (hFlow.jacobian_isUnit ⟨t,ht⟩ y) m₀ m₀
    rw [hzero,inner_zero_left,real_inner_self_eq_norm_sq] at h
    exact hm₀ (norm_eq_zero.mp ((sq_eq_zero_iff).mp h.symm))
  have hMove (z : SpaceTime) (hz : z ∈ J ∩ Y ⁻¹' O) :
      materialDerivative v b z = -(velocityJacobian v z).adjoint (b z) := by
    let y := Y z
    have ht : z.1 ∈ Ioo 0 T := hz.1.1
    let t : I := ⟨z.1,Ioo_subset_Icc_self ht⟩
    have hy : y ∈ O := hz.2
    have hHere : flowLift X (z.1,y) = z := Prod.ext rfl (hXY t z.2).2
    have hNh : I ∈ 𝓝 z.1 := Icc_mem_nhds ht.1 ht.2
    have hP : HasDerivAt (fun u => flowLift X (u,y)) (1,v z) z.1 := by
      have h := ((hasDerivAt_id z.1).hasDerivWithinAt.prodMk (hFlow.path_rate t y)).hasDerivAt hNh
      change HasDerivAt (fun u => flowLift X (u,y)) (1,v (flowLift X (z.1,y))) z.1 at h
      rwa [hHere] at h
    have hbAt := ((hb.mono (show J ⊆ S from prod_mono Ioo_subset_Icc_self Subset.rfl)).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz.1)).differentiableAt (by simp)
    have hBderiv : HasFDerivAt b (fderiv ℝ b z) (flowLift X (z.1,y)) := by
      rw [hHere]
      exact hbAt.hasFDerivAt
    have hLhs : HasDerivAt (b ∘ fun u => flowLift X (u,y)) (materialDerivative v b z) z.1 :=
      hBderiv.comp_hasDerivAt z.1 hP
    let L := (ContinuousLinearMap.apply ℝ Space m₀).comp
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
    have hI := (inverseFlowJacobian_hasDerivWithinAt_of_jacobian
      (hFlow.jacobian_rate t y) (hFlow.jacobian_isUnit t y)).hasDerivAt hNh
    have hRay : HasDerivAt (fun u => transportedPhaseCovector X m₀ (u,y))
        (-(velocityJacobian v z).adjoint (b z)) z.1 := by
      have h := L.hasFDerivAt.comp_hasDerivAt z.1 hI
      have he : transportedPhaseCovector X m₀ (z.1,y) = b z := by
        have hEq := (hPhase y hy t).symm
        change transportedPhaseCovector X m₀ (z.1,y) = b (flowLift X (z.1,y)) at hEq
        rwa [hHere] at hEq
      apply h.congr_deriv
      change (-(inverseFlowJacobian X (z.1,y)*velocityJacobian v (flowLift X (z.1,y)))).adjoint m₀ = _
      rw [hHere]
      simp only [mul_def,map_neg,adjoint_comp,neg_apply,ContinuousLinearMap.comp_apply]
      rw [← he]
      rfl
    have hNear : (b ∘ fun u => flowLift X (u,y)) =ᶠ[𝓝 z.1]
        fun u => transportedPhaseCovector X m₀ (u,y) := by
      filter_upwards [hNh] with u hu
      exact hPhase y hy ⟨u,hu⟩
    exact hLhs.unique (hRay.congr_of_eventuallyEq hNear)
  have hFamily : Function.update V₀ n (fun w => M n w.1+V₀ n w) = V := by
    funext j
    by_cases h : j = n
    · subst j
      rw [Function.update_self]
      exact funext hB
    · rw [Function.update_of_ne h,hV₀lt j h]
  have hEq := profile_actualTransverseForce_orderedJets_eq_spatialSource hT hp hn hO X Y v b c (M n)
    ell σ V₀ R hX hY.continuousOn hv hb hc (hU n hn₀).1 hell hσ hR
    (fun j hj => (hV₀ j hj).1) (fun z hz => (hV₀ 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).2 z hz)
    (hV₀n.trans hLong) hInv hNz hMove
    (fun w hw => by simpa only [F,hB] using hRead' hw)
    (fun z hz => by simpa only [F₀,hV₀n] using hMean z hz) []
  rw [hFamily] at hEq
  exact ⟨R,hR,hRead',hAng,fun t => hOff t t.property,hEq⟩

end ChaplyginBlowup.Acoustic
