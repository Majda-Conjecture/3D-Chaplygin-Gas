import ChaplyginBlowup.RayClosedZeroHistoryStageGeometry
import ChaplyginBlowup.OuterSeedFirstCenterFrame
import ChaplyginBlowup.OuterRayMatrixFromOddLayer

/-! Run the first outer comparison on the scheduled closed slab of the
same exact seed, once its actual particle traces and label bound are given. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open EulerContinuousTimeIntegral EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev

set_option maxHeartbeats 14500000 in
theorem exact_seed_first_closed_ray_geometry
    {X μ L Ccenter Gbase K HLabel : ℝ} {N b qProfile degree : ℕ}
    (hμ : 0 < μ) (hN : 2 ≤ N) (hGbase : 1 ≤ Gbase)
    (hL : SeedFirstRayFrequencyMargin qProfile L)
    (window : FirstSeedRaySchedule X (256*(1000000*neighborStabilityConstant)) Gbase K degree)
    (old : ExactOuterLayer μ (X^(1/4:ℝ)) 0) (seed : old.IsManuscriptSeed)
    (U : SpaceTime → SoundState)
    (cent : SeedMachCenterBound X (6*X^(-(498:ℝ))) μ (X^L) Ccenter
      N b qProfile U old.flow (baseCap := some Gbase))
    (paid : SeedFirstRayCenterPayment N qProfile X L Ccenter)
    (hLabel0 : 0 ≤ HLabel) (hLabel : HLabel ≤ K*X^degree) :
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let I := Icc (0:ℝ) S
    let ℓ := Real.exp (-8*z)
    let v (y : SpaceTime) := μ⁻¹ • old.flow.v (y.1/μ) y.2
    ∀ (Φ : SpaceTime → Space) (A : SmoothTimeField I Space Space) (P : Space → Trace S Space)
      (hS₀ : 0 ≤ S),
      ContDiff ℝ ∞ P →
      (∀ x, P x = (ContinuousLinearMap.const ℝ I) x+integral S hS₀ (A.superposition (P x))) →
      (∀ (t : I) x, A.field t x = v (t,x)) →
      (∀ x (t : I), P x t = Φ (t,x)) →
      ClosedSlabFlowRegularity S Φ v → Φ (0,0) = 0 →
      (∀ t ∈ I, ∀ ξ ∈ Metric.closedBall (0:Space) ℓ,
        ‖fderiv ℝ (fun y => velocityJacobian v (flowLift Φ (t,y))) ξ‖ ≤ HLabel) →
      ∃ D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ),
        (D.center:Space) = 0 ∧
        D.M = (fun (ξ : Metric.closedBall (0:Space) ℓ) t => velocityJacobian v (flowLift Φ (t,ξ))) ∧
        D.r = (fun (ξ : Metric.closedBall (0:Space) ℓ) t => transportedPhaseCovector Φ
          (EulerPacketCrossProduct.cross (axis 0) (axis 1)) (t,ξ)) ∧
        (∀ ξ, D.w ξ 0 = axis 1) ∧
        D.t₀ = 0 ∧ D.S = I ∧ D.targetTime = outerSlowWidth z 0 ∧ D.time D.H = S ∧
        D.δ = ℓ ∧ D.hchild = outerShearSize z 1 ∧ D.σ = Real.sqrt ((X^2)⁻¹) ∧
        D.ε = (X^500)⁻¹ ∧ D.y = X⁻¹ ∧ D.Θ ≤ 4*X^2 ∧
        D.a = 1 ∧ D.G = Gbase ∧ D.d = (X^L)^(-(1/4:ℝ))+ℓ*HLabel/(X^500)⁻¹ ∧
        1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1 ∧
        ∃ F F₁ Z Z₁, PhysicalGeometryConclusion D F F₁ Z Z₁ := by
  intro z S I ℓ v Φ A P hS₀ hP hEq hA hPX flow init hM
  have paidCenter := cent.first_ray_remainder paid
  have centerFrame := paidCenter.frame_on_first_window window hμ hN
  rcases centerFrame with ⟨B,E,p,q,h,_,hp₀,hq₀,height,coupling,tilt,_,_,base,law⟩
  rcases base with ⟨B₁,hBase⟩
  have covered := window.physical_window hμ
  have hSpos : 0 < S := (div_pos_iff_of_pos_right hμ).mp covered.1
  have hx : 16 ≤ X := window.1
  have oneX : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 16).trans hx
  have xpos := zero_lt_one.trans_le oneX
  have root : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul xpos.le]
    norm_num
  have width : outerSlowWidth z 0 = (X^498)⁻¹ := by
    change ((z^4)^498)⁻¹ = _
    rw [root]
  have life : S/μ < old.target+6*outerSlowWidth z 0/μ := by
    rw [seed.target,zero_add,width,← Real.rpow_natCast,← Real.rpow_neg xpos.le]
    exact covered.2
  have matrix := slow_center_matrix_of_odd_layer hμ old hSpos life Φ init
    (fun s hs => flow.path_rate ⟨s,hs⟩ 0)
  have win := window
  rcases win with ⟨_,hβ,hβ₁,hε,hε₁,hScale,hΘ,hTarget,hT,hShort,_,_,budget⟩
  let β := (X^2)⁻¹
  let ε := (X^500)⁻¹
  let Emax := (X^L)^(-(1/4:ℝ))
  have hEmax : 0 ≤ Emax := Real.rpow_nonneg (Real.rpow_nonneg xpos.le _) _
  have paidSmall := (budget (L := L) (E := Emax) (HLabel := HLabel)
    hL.comparison hEmax le_rfl hLabel0 hLabel).trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ oneX))
  have small : (256*(1000000*neighborStabilityConstant))*
      (ε*(4*X^2)*Gbase^2+(Emax+ℓ*HLabel/ε))*(4*X^2)^60 ≤ 1 := by
    simpa only [← add_assoc] using paidSmall
  have hShear (t : ℝ) (ht : t ∈ I) :
      velocityJacobian v (flowLift Φ (t,0)) = B t+h t • rankOne ℝ (q t) (p t)+E t :=
    (matrix t ht).2.trans (law t ht).2.2.2.2.2.2.2.1
  have hTime : (ε/1)*(X/Real.sqrt β) = outerSlowWidth z 0 := by
    rw [div_one,width]
    exact hTarget
  have child0 : 0 ≤ outerShearSize z 1 := Real.exp_nonneg _
  have ray := closedParticle_exists_zeroHistory_stage_geometry (ℓ := ℓ) hS₀ (Real.exp_nonneg _) hLabel0
    A hP hEq hA hPX B B₁ E p q h
    (a := 1) (ε := ε) (β := β) (x := X) (Θ := 4*X^2) (G := Gbase) (h₀ := X^1000)
    (ν := ℓ) (child := outerShearSize z 1) (Emax := Emax)
    (by norm_num) hε hε₁ hβ hβ₁ ((by norm_num : (2:ℝ) ≤ 16).trans hx) hΘ
    (by rwa [hTime,width]) (by rw [hTime,width,div_one]; exact hShort)
    hGbase hEmax (pow_pos xpos 1000) (Real.exp_nonneg _) child0 small
    (fun t ht => (hBase t ht).1) (fun t ht => (hBase t ht).2.1) (fun t ht => (hBase t ht).2.2)
    (fun t ht => (law t ht).2.2.2.2.2.2.2.2)
    (fun t ht => (law t ht).1) (fun t ht => (law t ht).2.1) (fun t ht => (law t ht).2.2.1)
    (fun t ht => (law t ht).2.2.2.2.1)
    (fun t ht => (law t ht).2.2.2.2.2.1)
    (fun t ht => (law t ht).2.2.2.2.2.2.1)
    hShear coupling (by simpa only [one_mul] using tilt) height (by simpa only [one_div] using hScale) hM
  rcases ray with ⟨u,hU₀,_,_,D,hCenter,hM',hR,hW,h0,hI,hTar,hEnd,hν,hChild,hσ,hε',hy,hΘ',ha,hG,hd,hBudget,F,F₁,Z,Z₁,hGeometry⟩
  refine ⟨D,congrArg Subtype.val hCenter,hM',?_,?_,h0,hI,hTar.trans hTime,hEnd,hν,hChild,hσ,hε',hy,hΘ',
    ha,hG,hd,hBudget,F,F₁,Z,Z₁,hGeometry⟩
  · rw [hR,hp₀,hq₀]
  · intro ξ
    rw [hW,hU₀,hq₀]

end ChaplyginBlowup.Seed
