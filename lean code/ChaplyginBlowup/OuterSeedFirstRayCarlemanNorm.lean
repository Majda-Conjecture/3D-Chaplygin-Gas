import ChaplyginBlowup.OuterSeedFirstRayAmplitudeGram
import ChaplyginBlowup.LinearEvolutionHomogeneousCarleman
import ChaplyginBlowup.DerivativeWeightProduct

/-! Read the first packet's normalized spatial label estimates on the
physical parent maps, with the original activation weight. -/

noncomputable section

open Set ContinuousLinearMap EulerLinearDuhamel
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev Variational DerivativeWeight

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 12500000 in
/-- From the spatial budgets of the old Gram coefficient and frame,
bound the actual homogeneous column and its physical lifting at all
spatial orders. The physical lift agrees with the same selected ray. -/
theorem FirstOuterRayPhysicalFlow.exists_gram_amplitude_label_bounds
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hK : 0 < K) (R : P₂ →ₗᵢ[ℝ] Space) (z₀ : P₂) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let L := Metric.closedBall (0:Space) ℓ
    let X (q : SpaceTime) := ray.maps q.1 q.2
    let Q (t : I) (y : Space) := (velocityJacobian X (t,y)).comp R.toContinuousLinearMap
    let G (t : I) (y : Space) := -(2:ℝ) •
      ((Ring.inverse (gramOperator (Q t y))).comp (Q t y).adjoint).comp
        ((velocityJacobian v (flowLift X (t,y))).comp (Q t y))
    let s₀ := leftEndpoint ray.time_pos.le
    ∀ (B : L → Trace T (P₂ →L[ℝ] P₂)) (U : ∀ y, Evolution T ray.time_pos.le (B y)),
      (∀ y t, B y t = G t y) →
      (∀ y (t : I), ray.data.w y (μ*t) = Q t y ((U y).propagator t s₀ z₀)) →
      ∀ (g : Trace T ℝ), (∀ t, 0 < g t) → g s₀ = 1 →
      ∀ C : ℝ, 0 ≤ C →
      (∀ y (l t : I), l ≤ t → ‖(U y).propagator t l‖ ≤ C*g t/g l) →
      ∃ W : Space → Trace T P₂, ContDiff ℝ ∞ W ∧
        (∀ (y : L) (t : I), W y t = (U y).propagator t s₀ z₀) ∧
        (∀ (y : L) (t : I), Q t y (W y t) = ray.data.w y (μ*t)) ∧
        ∀ {a r b rQ H : ℝ}, 0 ≤ a → 0 < r → 0 ≤ b → 0 ≤ rQ → 0 ≤ H →
          (∀ (j : ℕ), 0 < j → ∀ (t : I) (y : L),
            ‖iteratedFDerivWithin ℝ j (G t) L y‖ ≤ b*weight j a r) →
          (∀ (j : ℕ) (t : I) (y : L),
            ‖iteratedFDerivWithin ℝ j (Q t) L y‖ ≤ H*weight j a rQ) →
          let J := C*(1+T)
          let rad := 2*r*(1+J*b)
          ∀ (m : ℕ) (t : I) (y : L),
            ‖iteratedFDerivWithin ℝ m (fun x => W x t) L y‖ ≤
              g t*(2*J*‖z₀‖*weight m a rad) ∧
            ‖iteratedFDerivWithin ℝ m (fun x => Q t x (W x t)) L y‖ ≤
              g t*(6*H*J*‖z₀‖*weight m a (max rQ rad)) := by
  intro T I L X Q G s₀ B U hB hColumn g hg hg₀ C hC hProp
  obtain ⟨A,hA,hAE⟩ := ray.exists_smooth_gram_generator hK R B hB
  obtain ⟨W,hW,hWE,hStart,hRate⟩ := ray.exists_smooth_gram_columns hμ hℓ R z₀ B U hColumn
  refine ⟨W,hW,hWE,fun y t => (congrArg (Q t y) (hWE y t)).trans (hColumn y t).symm,?_⟩
  have hL : UniqueDiffOn ℝ L :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self hℓ)⟩
  intro a r b rQ H ha hr hb hrQ hH hGen hFrame J rad m t y
  have hAgent (s : I) : EqOn (fun x => A x s) (G s) L := by
    intro x hx
    exact (congrArg (fun F : Trace T (P₂ →L[ℝ] P₂) => F s) (hAE ⟨x,hx⟩)).trans (hB ⟨x,hx⟩ s)
  have hWexp := Evolution.homogeneous_labelJet_le_weight hL y.property A W
    hA.contDiffOn hW.contDiffOn z₀ (fun x hx => hStart ⟨x,hx⟩)
    (fun x hx s => by rw [hAE (⟨x,hx⟩ : L)]; exact hRate ⟨x,hx⟩ s) (hAE y) (U y)
    g hg hg₀ hC hb ha hr (hProp y) (fun j hj s => by
      rw [iteratedFDerivWithin_congr (hAgent s) y.property j]
      exact hGen j hj s y)
  refine ⟨hWexp m t,?_⟩
  have hQsm : ContDiffOn ℝ ∞ (Q t) L := by
    have hField := (closedSlab_spatialJacobian_time_derivative ray.time_pos ray.smooth_forward).1
    exact (hField.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩)).clm_comp contDiffOn_const
  let ev : Trace T P₂ →L[ℝ] P₂ := ContinuousMap.evalCLM ℝ t
  have hWs : ContDiffOn ℝ ∞ (fun x => W x t) L := ev.contDiff.comp_contDiffOn hW.contDiffOn
  let app : (P₂ →L[ℝ] Space) →L[ℝ] P₂ →L[ℝ] Space := (ContinuousLinearMap.apply ℝ Space).flip
  have hApp : ‖app‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro M
    rw [show app M = M by ext z; rfl,one_mul]
  have hJ : 0 ≤ J := mul_nonneg hC (by linarith [ray.time_pos])
  have hrad : 0 ≤ rad := by dsimp only [rad]; positivity
  have hWprod (n : ℕ) : ‖iteratedFDerivWithin ℝ n (fun x => W x t) L y‖ ≤
      (g t*(2*J*‖z₀‖))*weight n a rad :=
    (hWexp n t).trans_eq (by ring)
  have h := norm_iteratedFDerivWithin_bilinear_le_weight app hApp y.property hL hQsm hWs
    ha hrQ hrad hH (by positivity [hg t]) (fun j => hFrame j t y) hWprod m
  exact h.trans_eq (by ring)

end ChaplyginBlowup.Seed
