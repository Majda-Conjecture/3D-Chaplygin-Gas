import ChaplyginBlowup.SoundProfileClosedRecursionStep

/-! In the transverse source, eliminate the derivative of the current
mean using its own equation. Its undifferentiated fast interaction remains. -/
noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Seed

open Acoustic Angle

theorem profileLinearized_mean_add_on_interior {S : Set SpaceTime} {z : SpaceTime} {θ : ℝ}
    (hS : S ∈ 𝓝 z) (Z M : SpaceTime → SoundState) (P : SoundProfile)
    (hM : DifferentiableAt ℝ M z) (hP : DifferentiableAt ℝ P (z,θ)) :
    profileLinearized Z (fun e => M e.1+P e) (z,θ) =
      soundJetLinearizationWithin S Z M z + profileLinearized Z P (z,θ) := by
  have hLift := hM.hasFDerivAt.comp (z,θ) ((fst ℝ SpaceTime ℝ).hasFDerivAt (x := (z,θ)))
  have hJet : profileSlowJet (fun e => M e.1+P e) (z,θ) =
      fderiv ℝ M z+profileSlowJet P (z,θ) := by
    unfold profileSlowJet
    have hf : fderiv ℝ (fun e : SpaceTime × ℝ => M e.1+P e) (z,θ) =
        (fderiv ℝ M z).comp (fst ℝ SpaceTime ℝ) + fderiv ℝ P (z,θ) :=
      (hLift.add hP.hasFDerivAt).fderiv
    rw [hf]
    apply ContinuousLinearMap.ext
    intro e
    rfl
  simp only [profileLinearized,hJet,soundJetLinearizationWithin,fderivWithin_of_mem_nhds hS,
    soundJetResidual,add_apply,map_add,LinearMap.add_apply]
  abel

set_option maxHeartbeats 8000000 in
theorem transverseRemainder_after_mean_equation {T p : ℝ} {n : ℕ}
    {Z M F : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile} {Rt : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let fast (x : Space) (e : SpaceTime × ℝ) : SoundState :=
      (⟪m e.1,x⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0)
    let W (e : SpaceTime × ℝ) := M e.1+V n e
    ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ (V n) (S ×ˢ univ) →
    EqOn (soundJetLinearizationWithin S Z M) F S →
    EqOn F (fun z => -averageOf p (fun θ => profileKnownForce n (m z) V (z,θ)+
      fast (V n (z,θ)).fst (z,θ))) O →
    EqOn Rt (fun e => profileLinearized Z W e+profileKnownForce n (m e.1) V e+
      fast (W e).fst e) Oθ →
    EqOn Rt (fun e => profileLinearized Z (V n) e+
      (profileKnownForce n (m e.1) V e+fast (W e).fst e) -
      averageOf p (fun θ => profileKnownForce n (m e.1) V (e.1,θ)+
        fast (V n (e.1,θ)).fst (e.1,θ))) Oθ := by
  intro S O Oθ fast W hM hP hMean hSource hRt e he
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hs : S ∈ 𝓝 e.1 := Filter.mem_of_superset (hO.mem_nhds he.1) hOS
  have hNear : S ×ˢ (univ : Set ℝ) ∈ 𝓝 e :=
    Filter.mem_of_superset ((hO.prod isOpen_univ).mem_nhds he) (prod_mono hOS Subset.rfl)
  have hSplit := profileLinearized_mean_add_on_interior (θ := e.2) hs Z M (V n)
    (hM.differentiableOn (by simp) e.1 (hOS he.1) |>.differentiableAt hs)
    (hP.differentiableOn (by simp) e ⟨hOS he.1,he.2⟩ |>.differentiableAt hNear)
  change profileLinearized Z W e = _ at hSplit
  rw [hRt he]
  dsimp only at ⊢
  rw [hSplit,hMean (hOS he.1),hSource he.1]
  abel

end ChaplyginBlowup.Seed
