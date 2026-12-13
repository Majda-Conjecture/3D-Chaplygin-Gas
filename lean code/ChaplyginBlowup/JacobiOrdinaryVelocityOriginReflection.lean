import ChaplyginBlowup.JacobiNormalisedOriginReflection
import ChaplyginBlowup.JacobiOrdinaryExistence

/-! The identified Jacobi displacement also identifies the returned
Eulerian velocity, using its two original physical kinematic terms. -/

noncomputable section

open Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5000000 in
private theorem massScaling_originReflection {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ a, lagrangianMass X ρ (t,-a) = lagrangianMass X ρ (t,a))
    {M N : SlabEndomorphism T}
    (hM : ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ))
    (hN : ActsAsSlabCoefficient N (massNormalisationCoefficient X ρ))
    (u : TimeL2 T SpatialL2) :
    N (jacobiTimeReflection T u) = jacobiTimeReflection T (M u) := by
  apply Lp.ext
  filter_upwards [hN (jacobiTimeReflection T u),hM u,hMass,jacobiTimeReflection_ae u,
    jacobiTimeReflection_ae (M u)] with t hNt hMt hm hu hv
  apply Lp.ext
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae hMt
  filter_upwards [hNt,hNeg,hu,hv] with a h₀ h₁ h₂ h₃
  change M u t (-a) = massNormalisationCoefficient X ρ (t,-a) (u t (-a)) at h₁
  rw [h₀,h₃,h₁,h₂,map_neg]
  simp only [massNormalisationCoefficient,hm]

set_option maxHeartbeats 8000000 in
theorem OrdinaryJacobiSolution.velocity_eq_originReflection {T : ℝ} {X v : SpaceTime → Space}
    {ρ b : SpaceTime → ℝ}
    (hR : MeasurePreserving (fun z : SpaceTime => (z.1,-z.2)) (slabMassMeasure T ρ) (slabMassMeasure T ρ))
    (hX : Measure.QuasiMeasurePreserving (flowLift X) (slabVolume T) (slabVolume T))
    (hρ : slabVolume T ≪ slabMassMeasure T ρ)
    (hOdd : ∀ᵐ t ∂timeMeasure T, ∀ a, X (t,-a) = -X (t,a))
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ a, lagrangianMass X ρ (t,-a) = lagrangianMass X ρ (t,a))
    (hA : ∀ᵐ z ∂slabMassMeasure T ρ, velocityJacobian v (z.1,-z.2) = velocityJacobian v z)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {G H : MassSlabL2 T ρ} (Z : OrdinaryJacobiSolution X v ρ b G)
    (W : OrdinaryJacobiSolution X v ρ b H)
    (hDisp : W.displacement = jacobiGraphReflection T Z.displacement) :
    W.velocity = soundMassSlabReflection hR Z.velocity := by
  let S := soundMassSlabReflection hR
  have hEq {f g : MassSlabL2 T ρ} {u w : TimeL2 T SpatialL2}
      (hf : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), u t a = pullNormalised X ρ f (t,a))
      (hg : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), w t a = pullNormalised X ρ g (t,a))
      (he : w = jacobiTimeReflection T u) : g = S f := by
    apply L.injective
    rw [normalisedJacobi_originReflection hR hX hρ hOdd hMass L hL,
      normalisedJacobi_eq_of_pullback L hL hf,normalisedJacobi_eq_of_pullback L hL hg,he]
  have hξ : W.kinematics.ξ = S Z.kinematics.ξ :=
    hEq Z.kinematics.ξ_pullback W.kinematics.ξ_pullback
      ((congrArg (fun w => W.massScaling w.fst) hDisp).trans
        (massScaling_originReflection hMass Z.massScaling_rep W.massScaling_rep Z.displacement.fst))
  have hDξ : W.kinematics.Dξ = S Z.kinematics.Dξ :=
    hEq Z.kinematics.Dξ_pullback W.kinematics.Dξ_pullback
      ((congrArg (fun w => W.massScaling w.snd) hDisp).trans
        (massScaling_originReflection hMass Z.massScaling_rep W.massScaling_rep Z.displacement.snd))
  apply Lp.ext
  filter_upwards [W.kinematics.velocity_ae,hR.quasiMeasurePreserving.ae Z.kinematics.velocity_ae,hA,
    soundMassSlabReflection_ae hR Z.velocity,soundMassSlabReflection_ae hR Z.kinematics.ξ,
    soundMassSlabReflection_ae hR Z.kinematics.Dξ] with z hu hv ha hR₀ hR₁ hR₂
  change Z.velocity (z.1,-z.2) =
    Z.kinematics.Dξ (z.1,-z.2)-velocityJacobian v (z.1,-z.2) (Z.kinematics.ξ (z.1,-z.2)) at hv
  change S Z.velocity z = _ at hR₀
  change S Z.kinematics.ξ z = _ at hR₁
  change S Z.kinematics.Dξ z = _ at hR₂
  rw [hu,hξ,hDξ,hR₀,hR₁,hR₂,hv,ha,map_neg,neg_sub]
  abel

end ChaplyginBlowup.Acoustic
