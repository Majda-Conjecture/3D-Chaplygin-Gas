import ChaplyginBlowup.FirstPacketSamePrefixNewtonDerivativeClass
import ChaplyginBlowup.SoundProfileClosedIdentification
import ChaplyginBlowup.SoundProfileCylinderBoundsCongruence
import ChaplyginBlowup.OuterClosedSoundVelocityRepresentatives

/-! Use the same finite profiles and actual parent derivative arrays on
the parent's physical coefficient representatives. The closed identification
does not change any profile, cap, derivative grade or integration measure. -/

noncomputable section
open Set InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 18000000 in
theorem exists_first_ray_same_prefix_physical_parent_derivative_class :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {μ S ℓ K Rseed R B Tparent U : ℝ} {u : Flow} {N : ℕ}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
      (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
        (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v)),
      1 ≤ K → 1 ≤ Rseed → Rseed ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      WeightedSeedStateClass u (S/μ) (5/4) Rseed B →
      let T := S/μ
      let X (w : SpaceTime) := ray.maps w.1 w.2
      let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
      let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
      let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
      let W (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      let paid := max U (1+C*(1+Real.log (1+T)+Real.log K+B))
      ∀ {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
        (P : ClosedSoundProfilePrefix T (5/4) R N N X normal
          (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
        P.CommonCostBound U U →
        1 ≤ paid ∧ ∃ Q : ClosedSoundProfilePrefix T (5/4) R N N X normal
            (Metric.closedBall 0 (ℓ/2)) W φ amp leading,
          Q.mean = P.mean ∧ Q.oscillation = P.oscillation ∧
          Q.meanCap = P.meanCap ∧ Q.oscillationCap = P.oscillationCap ∧
          Q.CommonCostBound paid paid ∧
          ∃ H : ℝ, 1 ≤ H ∧ H ≤ Real.exp paid ∧
          (∀ (t : Icc (0:ℝ) T) j, j ≤ 2 → ∀ m x,
            ‖profileSlabTimeWordJet transverseLabelAngleAxis 1
              (profileSoundFibre (W ∘ Prod.fst)) j t m x‖ ≤ H*weight (m+j) Q.A Q.r) ∧
          (∀ (t : Icc (0:ℝ) T) j, j ≤ 2 → ∀ m x,
            ‖orderedWordJet transverseLabelAngleAxis
              (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ H*weight (m+j) Q.A Q.r) ∧
          ClosedProfileCylinderBounds T (5/4) R Q.A Q.r 3 (fun _ => 1)
            ((fun w => W w-((0,1):SoundState)) ∘ Prod.fst) (fun _ => H) := by
  obtain ⟨C,hC,join⟩ := exists_first_ray_same_prefix_newton_derivative_class
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K Rseed R B Tparent U u N ray coeff hK hRseed hRadius hWindow sol state
    T X Y normal φ old W paid amp leading P cost
  have sameParent : EqOn W old (Icc (0:ℝ) T ×ˢ (univ : Set Space)) :=
    fun _ hw => Prod.ext (coeff.velocity_agree hw) (coeff.sound_eq hw)
  obtain ⟨hPaid,Q₀,sameMean,sameOsc,sameMeanCap,sameOscCap,costQ,H,hH,hHex,
      oldWords,normalWords,_normalJets,_timeJets,parentWords⟩ :=
    join ray hK hRseed hRadius hWindow sol state
      ((coeff.velocity_closed.congr coeff.velocity_agree.symm).prodMk
        (coeff.sound_closed.congr coeff.sound_eq.symm)) P cost
  let Q := Q₀.of_closed_identification (X' := X) (fun _ _ => rfl) sameParent
  have sameFibre : EqOn (profileSoundFibre (W ∘ Prod.fst))
      (profileSoundFibre (old ∘ Prod.fst)) (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) :=
    fun _ hw => congrArg soundFibreEquiv (sameParent ⟨hw.1,mem_univ _⟩)
  exact ⟨hPaid,Q,sameMean,sameOsc,sameMeanCap,sameOscCap,costQ,H,hH,hHex,
    fun t j hj m x => (profileSlabTimeWordJet_congr_closed sameFibre 1 t j m).symm ▸
      oldWords t j hj m x,
    normalWords,parentWords.congr_closed
      (fun _ hw => congrArg (fun v : SoundState => v-((0,1):SoundState)) (sameParent hw.1))⟩

end ChaplyginBlowup.Seed
