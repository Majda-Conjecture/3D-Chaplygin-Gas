import ChaplyginBlowup.OuterSeedFirstPacketVelocityWords
import ChaplyginBlowup.ProfileCylinderRadius

/-! The selected first packet supplies its actual leading velocity
arrays at the enlarged radius used by the mean right inverse. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight TimeSobolev EulerPacketMovingFrame

theorem FirstOuterPacketCylinderWordBounds.exists_velocity_words_at_mean_radius
    {μ S ℓ K aw Rw Rmean budget : ℝ} {v : SpaceTime → Space}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K v} {hμ : 0 ≤ μ} {c : SpaceTime → ℝ} {N : ℕ}
    (packet : FirstOuterPacketCylinderWordBounds ray hμ c N aw Rw budget)
    (haw : 0 ≤ aw) (hRw : 0 < Rw) (hRmean : Rw ≤ Rmean)
    (hScale : 0 ≤ 1+K*(ℓ/2)/Rw) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let D := ray.data
    let ball := Metric.closedBall (0:Space) (K*(ℓ/2))
    let volumeCost := Real.sqrt Angle.period*(((volume : Measure Space) ball)^(1/2:ℝ)).toReal*
      (1+K*(ℓ/2)/Rw)^aw
    ∃ (F F₁ Z Z₁ : ℝ → ℝ) (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁)
      (hEnd : μ*T ≤ D.time D.H) (a : SpaceTime → Space) (V : ℕ → SoundProfile) (H r A : ℝ),
      let g := geometryActivationWeight geometry hμ hEnd
      let amp (t : I) := D.amplitude*g t
      let H₀ := ‖soundFibreEquiv.toContinuousLinearMap‖*(μ*H)
      let H₂ := volumeCost*H₀
      FirstOuterPacketLeadingProfilesOn ray c N a V ∧
      (∀ t, 0 < g t ∧ D.amplitude*g t ≤ 8*Real.exp 6*D.δ*D.hchild/D.s₀) ∧
      g (leftEndpoint ray.time_pos.le) = 1 ∧
      1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
      0 ≤ H₂ ∧ 0 ≤ H₀ ∧
      ∀ (t : I) j, j ≤ 2 → ∀ m,
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
          (fun z => Angle.profile ℓ z.2.2 • a (z.1,z.2.1)) j t m
        MemLp J 2 (profileCylinderMeasure aw Rmean) ∧
          lpNorm J 2 (profileCylinderMeasure aw Rmean) ≤ H₂*weight m A r ∧
          MemLp J ∞ (profileCylinderMeasure 0 Rmean) ∧
          lpNorm J ∞ (profileCylinderMeasure 0 Rmean) ≤ H₀*weight m A r := by
  intro T I D ball volumeCost
  obtain ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,leading,hg,hg₀,hH,hr,hA,cost,jets⟩ := packet
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,leading,hg,hg₀,hH,hr,hA,cost,?_,?_,?_⟩
  case refine_1 =>
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hScale _)) (by positivity)
  case refine_2 => positivity
  intro t j hj m J
  have u := jets t j hj m
  have h₂ := leading.velocityCylinderWords (D.amplitude*geometryActivationWeight geometry hμ hEnd t)⁻¹
    j t m u.2.1
  have h₀ := leading.velocityCylinderWords (D.amplitude*geometryActivationWeight geometry hμ hEnd t)⁻¹
    j t m u.2.2.2.1
  have large₂ := profileCylinder_memLp_lpNorm_of_larger_radius haw hRw hRmean h₂.1
  have large₀ := profileCylinder_memLp_lpNorm_of_larger_radius le_rfl hRw hRmean h₀.1
  refine ⟨large₂.1, ?_, large₀.1, large₀.2.trans (h₀.2.trans u.2.2.2.2.1)⟩
  simpa only [volumeCost, ball, mul_assoc] using large₂.2.trans (h₂.2.trans u.2.2.1)

end ChaplyginBlowup.Seed
