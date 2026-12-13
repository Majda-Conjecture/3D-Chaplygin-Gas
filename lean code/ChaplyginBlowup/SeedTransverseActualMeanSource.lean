import ChaplyginBlowup.SeedHistoryProjectedTransport
import ChaplyginBlowup.SoundProfileSlabRemainder

/-! Use the actual mean forcing and its unaveraged integrand in the
transverse transport of the same step. This leaves only the transport
geometry and the extra term linear in the mean velocity to estimate. -/
noncomputable section
open Set Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem ClosedProfileStepEquations.transverse_from_actual_mean {T p : ℝ} {k : ℕ}
    {Z F L : SpaceTime → SoundState} {m : SpaceTime → Space} {before : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {P : SoundProfile} {K K' : Set Space}
    (step : ClosedProfileStepEquations T p k Z L m before κ P K K') :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, m z ≠ 0) →
    (∀ z ∈ O, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) →
    ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ (before k) Ω →
    (∀ e ∈ Ω, ∃ a : ℝ, (before k e).fst = a • m e.1) →
    EqOn (soundJetLinearizationWithin S Z L) F S →
    EqOn F (fun z => -averageOf p (fun θ => profileKnownForce k (m z) before (z,θ)+
      (⟪m z,(before k (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O →
    ∃ Rt : SoundProfile, ContDiffOn ℝ ∞ Rt Ω ∧
      (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1) =
        Ray.amplitudeRhs (velocityJacobian v e.1) (m e.1) (κ e)-phaseTransverse (m e.1) (Rt e).fst) ∧
      ∀ e ∈ O ×ˢ (univ : Set ℝ),
        let l := ⟪m e.1,(before k e).fst⟫_ℝ/‖m e.1‖^2
        let J := velocityJacobian v e.1
        let Q := phaseTransverse (m e.1)
        Q (Rt e).fst = Q (l • (J-J.adjoint) (m e.1)-
          spatialGradient (fun y => (Z y).snd*(before k (y,e.2)).snd) e.1)+
          Q ((meanProfileIntegrandWithin S k m before e).fst+
            ⟪m e.1,(L e.1).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst+(F e.1).fst) := by
  intro S O Ω v hZ hm hn move hL hb par eq form
  obtain ⟨Rt,sm,rate,read⟩ := ClosedProfileStepEquations.projected_transport step hZ hm hn move hL hb par eq form
  refine ⟨Rt,sm,rate,?_⟩
  intro e he l J Q
  have near : S ∈ 𝓝 e.1 := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds he.1)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  rw [read e he,meanProfileIntegrandWithin_eq_open near,form he.1]
  simp only [Prod.fst_add,Prod.fst_neg,inner_add_right,add_smul,map_add,map_neg]
  abel

end ChaplyginBlowup.Seed
