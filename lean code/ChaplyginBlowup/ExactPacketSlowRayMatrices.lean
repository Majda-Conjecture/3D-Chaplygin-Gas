import ChaplyginBlowup.ExactPacketSlowParticleGradient
import ChaplyginBlowup.ClosedSlabFlowPhaseRate

/-! The deformation, physical slow velocity gradient, pressure Hessian
and transported label covector in Lemma 6.1 on one closed flow. -/

noncomputable section
open Set ContinuousLinearMap
namespace ChaplyginBlowup.Seed
open Acoustic

def SlowParticleRayMatrices (μ S : ℝ) (f : Flow) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let X := slowParticleMap μ Φ
  let I := Icc (0:ℝ) S
  ClosedSlabFlowRegularity S X (fun w => μ⁻¹ • f.v (w.1/μ) w.2) ∧
    (∀ a, velocityJacobian X (0,a) = 1) ∧
    ∀ a : Space,
      let F (s : ℝ) := velocityJacobian X (s,a)
      let M (s : ℝ) := slowParticleVelocityGradient μ f Φ (s,a)
      let H (s : ℝ) := slowPressureSpatialHessian μ f (s,Φ (s/μ) a)
      ∀ t ∈ I, IsUnit (F t) ∧ (H t).adjoint = H t ∧
        HasDerivWithinAt F ((M t).comp (F t)) I t ∧
        HasDerivWithinAt (fun s => (M s).comp (F s)) (-((H t).comp (F t))) I t ∧
        HasDerivWithinAt M (-(H t+(M t).comp (M t))) I t ∧
        ∀ n : Space, n ≠ 0 →
          let m (s : ℝ) := transportedPhaseCovector X n (s,a)
          m 0 = n ∧ m t ≠ 0 ∧ HasDerivWithinAt m (-((M t).adjoint (m t))) I t

theorem ExactPhysicalPacketCurvature.slow_ray_matrices
    {μ T U S absolute budget : ℝ} {f : Flow} (physical : ExactPhysicalPacketCurvature T absolute budget f)
    {Φ : ℝ → Space ≃ₜ Space}
    (regular : ClosedSlabFlowRegularity U (fun w => Φ w.1 w.2) (Function.uncurry f.v))
    (init : ∀ a, Φ 0 a = a) (hμ : 0 < μ) (hS : 0 < S) (window : U ≤ T) (slow : S/μ ≤ U) :
    SlowParticleRayMatrices μ S f Φ := by
  let X := slowParticleMap μ Φ
  have start (a : Space) : X (0,a) = a := by simpa only [X,slowParticleMap,zero_div] using init a
  have flow : ClosedSlabFlowRegularity S X (fun w => μ⁻¹ • f.v (w.1/μ) w.2) := regular.to_slow_time hμ slow
  have initial (a : Space) : velocityJacobian X (0,a) = 1 := by
    change fderiv ℝ (fun y => X (0,y)) a = _
    rw [show (fun y => X (0,y)) = id from funext start,fderiv_id]
    rfl
  obtain ⟨_smooth,symm⟩ := physical.slow_hessian_regular hμ hS (slow.trans window)
  refine ⟨flow,initial,?_⟩
  intro a F M H t ht
  have invertible : IsUnit (F t) := flow.jacobian_isUnit ⟨t,ht⟩ a
  have dF : HasDerivWithinAt F ((M t).comp (F t)) (Icc 0 S) t := flow.jacobian_rate ⟨t,ht⟩ a
  have dM : HasDerivWithinAt M (-(H t+(M t).comp (M t))) (Icc 0 S) t :=
    physical.slow_particle_riccati regular hμ window slow a ⟨t,ht⟩
  have second : HasDerivWithinAt (fun s => (M s).comp (F s)) (-((H t).comp (F t))) (Icc 0 S) t := by
    apply (dM.mul dF).congr_deriv
    apply ContinuousLinearMap.ext
    intro x
    change (-(H t+(M t).comp (M t))) (F t x)+M t (M t (F t x)) = -(H t (F t x))
    simp only [neg_apply,add_apply,comp_apply]
    abel
  refine ⟨invertible,symm _ ⟨ht,mem_univ _⟩,dF,second,dM,?_⟩
  intro n hn m
  have pull := transportedPhaseCovector_pullback invertible n
  have nonzero : m t ≠ 0 := by
    intro hz
    change (F t).adjoint (m t) = n at pull
    rw [hz,map_zero] at pull
    exact hn pull.symm
  exact ⟨transportedPhaseCovector_initial start n a,nonzero,flow.phase_rate hS.le n a ⟨t,ht⟩⟩

end ChaplyginBlowup.Seed
