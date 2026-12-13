import ChaplyginBlowup.FirstPacketNewtonGraphDerivativeClass
import ChaplyginBlowup.SoundProfilePrefixDerivativeClassWidening

/-! Put the same completed profiles in the derivative class of their
original parent and ray. No profile function or cap is reselected. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 10000000 in
theorem exists_first_ray_same_prefix_newton_derivative_class :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {μ S ℓ K Rseed R B Tparent U : ℝ} {u : Flow} {N : ℕ}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
      1 ≤ K → 1 ≤ Rseed → Rseed ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      WeightedSeedStateClass u (S/μ) (5/4) Rseed B →
      let T := S/μ
      let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := ray.maps z.1 z.2
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let normal (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
      let φ (z : SpaceTime) := innerSL ℝ n₀ (Y z)
      let old (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
      let ψ (z : SpaceTime) := -⟪normal z,u.v z.1 z.2⟫_ℝ
      let paid := max U (1+C*(1+Real.log (1+T)+Real.log K+B))
      ContDiffOn ℝ ∞ old slab →
      ∀ {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
        (P : ClosedSoundProfilePrefix T (5/4) R N N X normal
          (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
        P.CommonCostBound U U →
        1 ≤ paid ∧ ∃ Q : ClosedSoundProfilePrefix T (5/4) R N N X normal
            (Metric.closedBall 0 (ℓ/2)) old φ amp leading,
          Q.mean = P.mean ∧ Q.oscillation = P.oscillation ∧
          Q.meanCap = P.meanCap ∧ Q.oscillationCap = P.oscillationCap ∧
          Q.CommonCostBound paid paid ∧
          ∃ H : ℝ, 1 ≤ H ∧ H ≤ Real.exp paid ∧
          (∀ (t : Icc (0:ℝ) T) j, j ≤ 2 → ∀ m x,
            ‖profileSlabTimeWordJet transverseLabelAngleAxis 1
              (profileSoundFibre (old ∘ Prod.fst)) j t m x‖ ≤ H*weight (m+j) Q.A Q.r) ∧
          (∀ (t : Icc (0:ℝ) T) j, j ≤ 2 → ∀ m x,
            ‖orderedWordJet transverseLabelAngleAxis
              (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ H*weight (m+j) Q.A Q.r) ∧
          ProfileTotalJetBound T normal 2 0 Q.A Q.r (fun _ => H) ∧
          ProfileTotalJetBound T ψ 2 0 Q.A Q.r (fun _ => H) ∧
          ClosedProfileCylinderBounds T (5/4) R Q.A Q.r 3 (fun _ => 1)
            ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) (fun _ => H) := by
  obtain ⟨C,hC,derivatives⟩ := exists_first_ray_newton_graph_derivative_class
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K Rseed R B Tparent U u N ray hK hRseed hRadius hWindow sol state
    T slab X Y normal φ old ψ paid hOld amp leading P hCost
  obtain ⟨H,r,A,hH,hr,hA,cost,oldWords,normalWords,normalJets,timeJets,parentWords⟩ :=
    derivatives ray hK hRseed hRadius hWindow sol state hOld
  obtain ⟨Q,sameMean,sameOsc,sameMeanCap,sameOscCap,hQA,hQr,costQ⟩ :=
    P.exists_same_profiles_with_derivative_class hCost A r
  have paidBounds : 1 ≤ paid ∧ U ≤ paid ∧ 1+A ≤ paid ∧ Real.log r ≤ paid ∧ Real.log H ≤ paid := by
    have hU : 1 ≤ U := (le_add_of_nonneg_right P.exponent_nonneg).trans hCost.1
    have hTop : 1+C*(1+Real.log (1+T)+Real.log K+B) ≤ paid := le_max_right _ _
    refine ⟨hU.trans (le_max_left _ _),le_max_left _ _,?_,?_,?_⟩ <;>
      linarith only [cost,hTop,Real.log_nonneg hH,Real.log_nonneg hr,hA]
  have hJoin : A ≤ Q.A ∧ r ≤ Q.r := by
    rw [hQA,hQr]
    exact ⟨le_max_right _ _,le_max_right _ _⟩
  refine ⟨paidBounds.1,Q,sameMean,sameOsc,sameMeanCap,sameOscCap,
    costQ.mono (max_le paidBounds.2.1 (by simpa only [max_eq_right hr] using paidBounds.2.2.2.1))
      (max_le paidBounds.2.1 paidBounds.2.2.1),
    H,hH,(Real.log_le_iff_le_exp (zero_lt_one.trans_le hH)).mp paidBounds.2.2.2.2,?_,?_,
    normalJets.mono_weight hJoin.1 (zero_le_one.trans hr) hJoin.2 le_rfl (fun _ _ => zero_le_one.trans hH),
    timeJets.mono_weight hJoin.1 (zero_le_one.trans hr) hJoin.2 le_rfl (fun _ _ => zero_le_one.trans hH),
    parentWords.mono hJoin.1 (zero_le_one.trans hr) hJoin.2 le_rfl (fun _ _ => zero_le_one.trans hH)⟩
  case refine_1 =>
    exact fun t j hj m x => (oldWords t j hj m x).trans
      (mul_le_mul_of_nonneg_left (weight_le_of_parameters hJoin.1 (zero_le_one.trans hr) hJoin.2 (m+j))
        (zero_le_one.trans hH))
  case refine_2 =>
    exact fun t j hj m x => (normalWords t j hj m x).trans
      (mul_le_mul_of_nonneg_left (weight_le_of_parameters hJoin.1 (zero_le_one.trans hr) hJoin.2 (m+j))
        (zero_le_one.trans hH))

end ChaplyginBlowup.Seed
