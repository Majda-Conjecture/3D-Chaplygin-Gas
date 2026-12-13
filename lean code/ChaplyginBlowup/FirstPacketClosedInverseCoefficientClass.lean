import ChaplyginBlowup.OuterSeedFirstRayFiniteProfileCoefficients
import ChaplyginBlowup.ProfileTotalJetCongruence
import ChaplyginBlowup.OuterClosedBackgroundIdentification

/-! Transfer the actual finite coefficient arrays to the same closed
inverse background and flow, keeping the original phase normal and costs. -/

noncomputable section
open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- This is the actual first-ray coefficient constructor followed by
closed identification. No derivative array or larger cost is assumed. -/
theorem exists_first_ray_closed_inverse_coefficient_class (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ S ℓ K R B Tparent : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun w => u.v w.1 w.2))
      (A : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
        (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v))
      (Ψ : ℝ → Space ≃ₜ Space),
      EqOn Ψ ray.maps (Icc 0 (S/μ)) → 1 ≤ K → 1 ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      WeightedSeedStateClass u (S/μ) (5/4) R B →
      let T := S/μ
      let W (w : SpaceTime) : SoundState := (A.V w,A.C w)
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Ψ w.1).symm w.2
      let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
      let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
      let inv (w : SpaceTime) := (⟪normal w,normal w⟫:ℝ)⁻¹
      ∃ H r a L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ a ∧ 1 ≤ L ∧
        Real.log H+Real.log r+a+Real.log L ≤ C*(1+Real.log (1+T)+Real.log K+B) ∧
        let budget j := H*profileTimeFactor L j
        ProfileTotalJetBound T A.V N 0 a r (fun _ => H) ∧
        ProfileTotalJetBound T A.C (N+1) 0 a r (fun _ => H) ∧
        ProfileTotalJetBound T (soundFibreEquiv ∘ W) (N+1) 0 a r (fun _ => H) ∧
        ProfileTotalJetBound T normal (N+1) 0 a r budget ∧
        ProfileTotalJetBound T inv (N+1) 0 a r budget ∧
        ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 a r budget ∧
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 a r budget ∧
        ProfileTotalJetBound T (A.V ∘ flowLift X) (N+1) 0 a r budget := by
  obtain ⟨C,hC,coefficients⟩ := exists_first_ray_finite_profile_coefficient_class N
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K R B Tparent u ray A Ψ same hK hR hParent sol state T W X Y Y₀ normal inv
  obtain ⟨H,r,a,L,hH,hr,ha,hL,cost,hV,hSound,hState,hNormal,hInv,hDX,hDY,hVX⟩ :=
    coefficients ray hK hR hParent sol state
      ((A.velocity_closed.congr A.velocity_agree.symm).prodMk
        (A.sound_closed.congr A.sound_eq.symm))
  refine ⟨H,r,a,L,hH,hr,ha,hL,cost,hV.congr_closed A.velocity_agree,
    hSound.congr_closed A.sound_eq,
    hState.congr_closed (fun w hw => congrArg soundFibreEquiv
      (Prod.ext (A.velocity_agree hw) (A.sound_eq hw))),hNormal,hInv,
    hDX.congr_closed ?_,hDY.congr_closed ?_,hVX.congr_closed ?_⟩
  · exact fun w hw => congrArg (fun M : Space ≃ₜ Space => fderiv ℝ (M : Space → Space) w.2) (same hw.1)
  · exact fun w hw => congrArg (fun M : Space ≃ₜ Space =>
      fderiv ℝ (M.symm : Space → Space) (M w.2)) (same hw.1)
  · exact fun w hw => (A.velocity_agree
      (show (w.1,X w) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨hw.1,mem_univ _⟩)).trans
        (congrArg (fun M : Space ≃ₜ Space => u.v w.1 (M w.2)) (same hw.1))

end ChaplyginBlowup.Seed
