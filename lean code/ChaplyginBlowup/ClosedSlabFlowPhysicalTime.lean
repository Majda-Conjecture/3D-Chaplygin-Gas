import ChaplyginBlowup.ClosedSlabFlowEvolution
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Return an actual slow flow to the original physical time. The
spatial Jacobian acts on the same particle labels in both clocks. -/

noncomputable section
open Set ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

/-- Rescale both closed-slab variational equations and identify the velocity
Jacobian on the same particle at the two corresponding times. -/
theorem ClosedSlabFlowRegularity.to_physical_time {S μ : ℝ} (hμ : 0 < μ)
    {X v : SpaceTime → Space}
    (h : ClosedSlabFlowRegularity S X (fun z => μ⁻¹ • v (z.1/μ,z.2))) :
    let T := S/μ
    let w (z : SpaceTime) := μ⁻¹ • v (z.1/μ,z.2)
    let Xp (z : SpaceTime) := X (μ*z.1,z.2)
    ClosedSlabFlowRegularity T Xp v ∧
      ∀ t x, velocityJacobian Xp (t,x) = velocityJacobian X (μ*t,x) ∧
        velocityJacobian v (flowLift Xp (t,x)) = μ • velocityJacobian w (flowLift X (μ*t,x)) := by
  intro T w Xp
  let I := Icc (0:ℝ) T
  let J := Icc (0:ℝ) S
  let a (t : ℝ) := μ*t
  let C (z : SpaceTime) := (a z.1,z.2)
  have hTop : μ*T = S := by dsimp only [T]; field_simp
  have hMap : MapsTo a I J := fun t ht => ⟨mul_nonneg hμ.le ht.1,
    (mul_le_mul_of_nonneg_left ht.2 hμ.le).trans_eq hTop⟩
  let u (t : I) : J := ⟨a t,hMap t.property⟩
  have hC : Continuous C := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hCmap : MapsTo C (I ×ˢ (univ : Set Space)) (J ×ˢ (univ : Set Space)) :=
    fun _ hz => ⟨hMap hz.1,mem_univ _⟩
  have hJ (t : ℝ) (x : Space) : velocityJacobian Xp (t,x) = velocityJacobian X (μ*t,x) := rfl
  have he (t : ℝ) (x : Space) : μ • w (μ*t,x) = v (t,x) := by
    change μ • (μ⁻¹ • v ((μ*t)/μ,x)) = v (t,x)
    rw [show μ*t/μ = t by field_simp,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  have hV (t : ℝ) (x : Space) : velocityJacobian v (t,x) = μ • velocityJacobian w (μ*t,x) := by
    have hFun : (fun y => v (t,y)) = μ • (fun y => w (μ*t,y)) := funext fun y => (he t y).symm
    change fderiv ℝ (fun y => v (t,y)) x = μ • fderiv ℝ (fun y => w (μ*t,y)) x
    rw [hFun,fderiv_const_smul_field]
    rfl
  have hM (t : ℝ) (x : Space) :
      velocityJacobian v (flowLift Xp (t,x)) = μ • velocityJacobian w (flowLift X (μ*t,x)) :=
    hV t (Xp (t,x))
  have da (t : ℝ) : HasDerivWithinAt a μ I t := by
    simpa only [a,id_eq,mul_one] using ((hasDerivAt_id t).const_mul μ).hasDerivWithinAt (s := I)
  refine ⟨⟨h.continuous_position.comp hC.continuousOn hCmap,?_,?_,?_,?_,?_⟩,fun t x => ⟨hJ t x,hM t x⟩⟩
  · exact h.continuous_forward.comp hC.continuousOn hCmap
  · apply ((h.continuous_gradient.comp hC.continuousOn hCmap).const_smul μ).congr
    exact fun z _ => hM z.1 z.2
  · intro t x
    have hd := (h.path_rate (u t) x).scomp (t:ℝ) (da t) hMap
    exact (he t (Xp (t,x))) ▸ hd
  · intro t x
    have hd := (h.jacobian_rate (u t) x).scomp (t:ℝ) (da t) hMap
    have hv : velocityJacobian v (flowLift Xp (t,x))*velocityJacobian Xp (t,x) =
        μ • (velocityJacobian w (flowLift X (μ*t,x))*velocityJacobian X (μ*t,x)) := by
      rw [hM,hJ]
      change (μ • velocityJacobian w (flowLift X (μ*t,x))).comp (velocityJacobian X (μ*t,x)) = _
      rw [ContinuousLinearMap.smul_comp]
      rfl
    exact hv.symm ▸ hd
  · exact fun t x => h.jacobian_isUnit (u t) x

end ChaplyginBlowup.Acoustic
