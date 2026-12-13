import ChaplyginBlowup.RayClosedZeroHistoryPaths
import ChaplyginBlowup.OuterRayStageRenewalBudget
import Mathlib.Analysis.Calculus.MeanValue

/-! The first outer ray comparison on the closed, actual particle slab.
At zero history the initial ray and transverse amplitude agree at all
labels, so only the shear has a label error. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open EulerContinuousTimeIntegral EulerPacketMovingFrame EulerPacketRay EulerPacketNormalizedPrimary
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev

set_option maxHeartbeats 16000000 in
theorem closedParticle_exists_zeroHistory_stage_geometry
    {S ℓ HLabel : ℝ} (hS₀ : 0 ≤ S) (hℓ : 0 ≤ ℓ) (hLabel₀ : 0 ≤ HLabel)
    (A : SmoothTimeField (Icc (0:ℝ) S) Space Space)
    {X v : SpaceTime → Space} {P : Space → Trace S Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ a, P a = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) S)) a+
      integral S hS₀ (A.superposition (P a)))
    (hA : ∀ (t : Icc (0:ℝ) S) x, A.field t x = v (t,x))
    (hPX : ∀ a (t : Icc (0:ℝ) S), P a t = X (t,a))
    (B B₁ E₀ : ℝ → Space →L[ℝ] Space)
    (p q : ℝ → Space) (h : ℝ → ℝ)
    {a ε β x Θ G h₀ ν child Emax : ℝ}
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1/16) (hx : 2 ≤ x)
    (hΘ : 2+(Real.sqrt β)⁻¹+x/Real.sqrt β ≤ Θ)
    (hS : (ε/a)*(x/Real.sqrt β) ≤ S)
    (hShort : S ≤ (ε/a)*(x/Real.sqrt β)+(ε/a)*Θ⁻¹^60)
    (hG : 1 ≤ G) (hEmax : 0 ≤ Emax) (hh₀ : 0 < h₀)
    (hν : 0 ≤ ν) (hChild : 0 ≤ child)
    (hSmall : (256*(1000000*neighborStabilityConstant))*(ε*Θ*G^2+(Emax+ℓ*HLabel/ε))*Θ^60 ≤ 1)
    (hB : ∀ t ∈ Icc 0 S, HasDerivWithinAt B (B₁ t) (Icc 0 S) t)
    (hB₀ : ∀ t ∈ Icc 0 S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ Icc 0 S, ‖B₁ t‖ ≤ G^2)
    (hErr : ∀ t ∈ Icc 0 S, ‖E₀ t‖ ≤ Emax)
    (hpN : ∀ t ∈ Icc 0 S, ‖p t‖ = 1) (hqN : ∀ t ∈ Icc 0 S, ‖q t‖ = 1)
    (hpq : ∀ t ∈ Icc 0 S, ⟪p t,q t⟫ = 0)
    (hp : ∀ t ∈ Icc 0 S, HasDerivWithinAt p (rayRate (B t) (p t)) (Icc 0 S) t)
    (hq : ∀ t ∈ Icc 0 S, HasDerivWithinAt q (velocityRate (B t) (p t) (q t)) (Icc 0 S) t)
    (hh : ∀ t ∈ Icc 0 S, HasDerivWithinAt h
      ((-⟪p t,B t (p t)⟫-⟪q t,B t (q t)⟫)*h t) (Icc 0 S) t)
    (hShear : ∀ t ∈ Icc 0 S, velocityJacobian v (flowLift X (t,0)) =
      B t+h t • rankOne ℝ (q t) (p t)+E₀ t)
    (hCoupling : ⟪p 0,B 0 (q 0)⟫ = a)
    (hTilt : ⟪EulerPacketCrossProduct.cross (p 0) (q 0),B 0 (q 0)⟫ = a*β)
    (hHeight : h 0 = h₀) (hScale : h₀ = a/ε^2)
    (hMLabel : ∀ t ∈ Icc 0 S, ∀ ξ ∈ Metric.closedBall (0 : Space) ℓ,
      ‖fderiv ℝ (fun a => velocityJacobian v (flowLift X (t,a))) ξ‖ ≤ HLabel) :
    let Label := Metric.closedBall (0 : Space) ℓ
    let n := EulerPacketCrossProduct.cross (p 0) (q 0)
    let M (ξ : Label) (t : ℝ) := velocityJacobian v (flowLift X (t,ξ))
    let r (ξ : Label) (t : ℝ) := transportedPhaseCovector X n (t,ξ)
    ∃ u : Label → ℝ → Space,
      (∀ ξ, u ξ 0 = q 0) ∧
      (∀ ξ t, t ∈ Icc 0 S → HasDerivWithinAt (u ξ)
        (amplitudeRhs (M ξ t) (r ξ t) (u ξ t)) (Icc 0 S) t) ∧
      (∀ ξ t, t ∈ Icc 0 S → ⟪r ξ t,u ξ t⟫ = 0) ∧
      ∃ D : PhysicalGeometryData Label,
        D.center = ⟨0,Metric.mem_closedBall_self hℓ⟩ ∧ D.M = M ∧ D.r = r ∧ D.w = u ∧
        D.t₀ = 0 ∧ D.S = Icc 0 S ∧ D.targetTime = (ε/a)*(x/Real.sqrt β) ∧ D.time D.H = S ∧
        D.δ = ν ∧ D.hchild = child ∧ D.σ = Real.sqrt β ∧ D.ε = ε ∧ D.y = x⁻¹ ∧ D.Θ ≤ Θ ∧
        D.a = a ∧ D.G = G ∧ D.d = Emax+ℓ*HLabel/ε ∧
        1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1 ∧
        ∃ F F₁ Z Z₁, PhysicalGeometryConclusion D F F₁ Z Z₁ := by
  intro Label n M r
  let center : Label := ⟨0,Metric.mem_closedBall_self hℓ⟩
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl,hS₀⟩
  have ortho : Orthonormal ℝ (frame (p 0) (q 0)) := frame_orthonormal _ _
    (by rw [real_inner_self_eq_norm_sq,hpN 0 h0]; norm_num)
    (by rw [real_inner_self_eq_norm_sq,hqN 0 h0]; norm_num) (hpq 0 h0)
  have hn : ‖n‖ = 1 := by simpa [n,frame] using ortho.norm_eq_one (2:Fin 3)
  have hn₀ : n ≠ 0 := by intro hz; rw [hz,norm_zero] at hn; norm_num at hn
  have hnq : ⟪n,q 0⟫ = 0 :=
    (real_inner_comm _ _).trans (inner_cross_second (p 0) (q 0))
  have paths := closedParticle_exists_zeroHistory_family hS₀ A hP hEq hA hPX hn₀ hnq
  rcases paths with ⟨uFull,init,smooth,continuous,rates⟩
  let u (ξ : Label) := uFull (ξ:Space)
  let d := Emax+ℓ*HLabel/ε
  let E (ξ : Label) (t : ℝ) := E₀ t+(M ξ t-M center t)
  have hd : 0 ≤ d := add_nonneg hEmax (div_nonneg (mul_nonneg hℓ hLabel₀) hε.le)
  have neigh (ξ : Label) (t : ℝ) (ht : t ∈ Icc 0 S) :
      M ξ t = B t+h t • rankOne ℝ (q t) (p t)+E ξ t := by
    dsimp only [E]
    have hCenter : M center t = B t+h t • rankOne ℝ (q t) (p t)+E₀ t := hShear t ht
    rw [hCenter]
    abel
  have hE (ξ : Label) (t : ℝ) (ht : t ∈ Icc 0 S) : ‖E ξ t‖ ≤ d := by
    have label : ‖(ξ:Space)‖ ≤ ℓ := by
      simpa only [Label,Metric.mem_closedBall,dist_zero_right] using ξ.property
    have grad (a : Space) (ha : a ∈ Metric.closedBall (0:Space) ℓ) :
        DifferentiableAt ℝ (fun y => velocityJacobian v (flowLift X (t,y))) a :=
      (smooth t ht).differentiable (by simp) a
    have diff : ‖M ξ t-M center t‖ ≤ HLabel*‖(ξ:Space)‖ := by
      simpa only [sub_zero] using (convex_closedBall (0:Space) ℓ).norm_image_sub_le_of_norm_fderiv_le
        grad (hMLabel t ht) (Metric.mem_closedBall_self hℓ) ξ.property
    apply (norm_add_le _ _).trans
    apply add_le_add (hErr t ht)
    refine diff.trans ((mul_le_mul_of_nonneg_left label hLabel₀).trans ?_)
    rw [mul_comm HLabel ℓ]
    apply (le_div_iff₀ hε).mpr
    exact mul_le_of_le_one_right (mul_nonneg hℓ hLabel₀) hε₁
  have r₀ (ξ : Label) : r ξ 0 = n := (init ξ).1
  have u₀ (ξ : Label) : u ξ 0 = q 0 := (init ξ).2
  have hr (ξ : Label) (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt (r ξ) (-(M ξ t).adjoint (r ξ t)) (Icc 0 S) t := (rates ξ t ht).2.2.1
  have hu (ξ : Label) (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt (u ξ) (amplitudeRhs (M ξ t) (r ξ t) (u ξ t)) (Icc 0 S) t := (rates ξ t ht).2.2.2
  have tangent (ξ : Label) (t : ℝ) (ht : t ∈ Icc 0 S) : ⟪r ξ t,u ξ t⟫ = 0 := (rates ξ t ht).2.1
  have qself : ⟪q 0,q 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hqN 0 h0]; norm_num
  have nearR (ξ : Label) : 3*‖r ξ 0-(1:ℝ) • n‖/(1*ε) ≤ d := by
    simpa only [r₀ ξ,one_smul,sub_self,norm_zero,mul_zero,zero_div] using hd
  have nearU (ξ : Label) : 2*‖u ξ 0-q 0‖/ε ≤ d := by
    simpa only [u₀ ξ,sub_self,norm_zero,mul_zero,zero_div] using hd
  refine ⟨u,u₀,hu,tangent,?_⟩
  have geometry := exists_stage_geometry_with_frame_renewal_budget (t₀ := 0) (s₀ := 1) center
    B B₁ M E p q h r u (q 0)
    ha hε hε₁ hβ hβ₁ hx hΘ (by simpa only [zero_add] using hS)
    (by simpa only [zero_add] using hShort) hG hd hh₀ (by norm_num) hν hChild hSmall
    hB hB₀ hB₁ (fun ξ => continuous ξ) hE hpN hqN hpq hp hq hh neigh hCoupling hTilt hHeight hScale
    hr hu (fun ξ => tangent ξ 0 h0) qself (hpq 0 h0).le nearR nearU
  simpa only [zero_add] using geometry

end ChaplyginBlowup.Acoustic
