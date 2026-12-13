import ChaplyginBlowup.SeedHistoryTransverseReadout

/-! The projected source in the transverse transport law of every completed
step. The derivative of the mean is removed by its own equation; the
material derivative of the incoming longitudinal amplitude disappears
under the same projection that drives the selected transverse correction. -/
noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

set_option maxHeartbeats 18000000 in
theorem ClosedProfileStepEquations.projected_transport {T p : ℝ} {k : ℕ}
    {Z F L : SpaceTime → SoundState} {m : SpaceTime → Space} {before : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {P : SoundProfile} {K K' : Set Space}
    (step : ClosedProfileStepEquations T p k Z L m before κ P K K') :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let c (z : SpaceTime) := (Z z).snd
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, m z ≠ 0) →
    (∀ z ∈ O, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) →
    ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ (before k) Ω →
    (∀ e ∈ Ω, ∃ a : ℝ, (before k e).fst = a • m e.1) →
    EqOn (soundJetLinearizationWithin S Z L) F S →
    EqOn F (fun z => -averageOf p (fun θ => profileKnownForce k (m z) before (z,θ)+
      (⟪m z,(before k (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O →
    ∃ Rt : SoundProfile,
      ContDiffOn ℝ ∞ Rt Ω ∧
      (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1) =
        Ray.amplitudeRhs (velocityJacobian v e.1) (m e.1) (κ e)-phaseTransverse (m e.1) (Rt e).fst) ∧
      let fast (x : Space) (e : SpaceTime × ℝ) : SoundState :=
        (⟪m e.1,x⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)
      let U (e : SpaceTime × ℝ) := L e.1+before k e
      let H (e : SpaceTime × ℝ) := profileKnownForce k (m e.1) before e
      let av (z : SpaceTime) := averageOf p (fun θ => H (z,θ)+fast (before k (z,θ)).fst (z,θ))
      ∀ e ∈ Oθ,
        let l := ⟪m e.1,(before k e).fst⟫_ℝ/‖m e.1‖^2
        let J := velocityJacobian v e.1
        let Q := phaseTransverse (m e.1)
        Q (Rt e).fst = Q (l • (J-J.adjoint) (m e.1)-
          spatialGradient (fun y => c y*(before k (y,e.2)).snd) e.1)+
          Q (H e+fast (U e).fst e).fst-Q (av e.1).fst := by
  intro S O Ω Oθ v c hZ hm hm₀ hMove hL hP hPar hMean hSource
  obtain ⟨_,_,Rt,Rl,hRt,_,hRE,_,_,_,_,_,hRate,_⟩ := step
  refine ⟨Rt,hRt,hRate,?_⟩
  intro fast U H av e he l Jv Q
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hθ : Oθ ⊆ Ω := prod_mono hOS Subset.rfl
  have hNear := hO.mem_nhds he.1
  have hNθ := (hO.prod isOpen_univ).mem_nhds he
  have hReplace := transverseRemainder_after_mean_equation (T := T) hL hP hMean hSource hRE he
  have hProj := projectedLongitudinalSource_of_parallel_slice hO he.1
    (((hZ.fst.mono hOS).contDiffAt hNear).differentiableAt (by simp))
    (((hZ.snd.mono hOS).contDiffAt hNear).differentiableAt (by simp))
    (((hm.mono hOS).contDiffAt hNear).differentiableAt (by simp))
    (fun y hy => hm₀ y (hOS hy))
    (((hP.mono hθ).contDiffAt hNθ).differentiableAt (by simp))
    (fun y hy => hPar (y,e.2) ⟨hOS hy,mem_univ _⟩) (hMove e.1 he.1)
  have hProjected : Q (profileLinearized Z (before k) e).fst =
      Q (l • (Jv-Jv.adjoint) (m e.1)-spatialGradient (fun y => c y*(before k (y,e.2)).snd) e.1) := hProj
  change Rt e = profileLinearized Z (before k) e+(H e+fast (U e).fst e)-av e.1 at hReplace
  rw [hReplace,Prod.fst_sub,Prod.fst_add,map_sub,map_add,hProjected]

set_option maxHeartbeats 18000000 in
theorem FiniteProfileConstruction.completed_projected_transport {T p : ℝ} {N k : ℕ}
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space} {ini V : ℕ → SoundProfile}
    (h : FiniteProfileConstruction T p Z m ini N V) (hT : 0 < T) (hp : 0 < p) (hk : 2 ≤ k) (hkN : k < N) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let c (z : SpaceTime) := (Z z).snd
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, c z ≠ 0) → (∀ z ∈ S, m z ≠ 0) →
    (∀ z ∈ O, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) →
    ContDiffOn ℝ ∞ (ini 2) Ω → (∀ e ∈ Ω, ∃ a : ℝ, (ini 2 e).fst = a • m e.1) →
    ∃ (before : ℕ → SoundProfile) (L : SpaceTime → SoundState)
        (κ : SpaceTime × ℝ → Space) (Rt : SoundProfile),
      FiniteProfileConstruction T p Z m ini k before ∧
      V k = (fun e => before k e+L e.1+(κ e,0)) ∧ (∀ x θ, κ ((0,x),θ) = 0) ∧
      ContDiffOn ℝ ∞ Rt Ω ∧
      (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1) =
        Ray.amplitudeRhs (velocityJacobian v e.1) (m e.1) (κ e)-phaseTransverse (m e.1) (Rt e).fst) ∧
      let fast (x : Space) (e : SpaceTime × ℝ) : SoundState :=
        (⟪m e.1,x⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)
      let U (e : SpaceTime × ℝ) := L e.1+before k e
      let H (e : SpaceTime × ℝ) := profileKnownForce k (m e.1) before e
      let av (z : SpaceTime) := averageOf p (fun θ => H (z,θ)+fast (before k (z,θ)).fst (z,θ))
      ∀ e ∈ Oθ,
        let l := ⟪m e.1,(before k e).fst⟫_ℝ/‖m e.1‖^2
        let J := velocityJacobian v e.1
        let Q := phaseTransverse (m e.1)
        Q (Rt e).fst = Q (l • (J-J.adjoint) (m e.1)-
          spatialGradient (fun y => c y*(before k (y,e.2)).snd) e.1)+
          Q (H e+fast (U e).fst e).fst-Q (av e.1).fst := by
  intro S O Ω Oθ v c hZ hm hc₀ hm₀ hMove hi hiPar
  obtain ⟨before,F,L,κ,P,K,J,hPrev,hFinal,hL,_,hInit,hMean,hSource,_,_,_,_,_,hStep⟩ :=
    h.completed_step_decomposition k hk hkN
  obtain ⟨hP,hPar⟩ := hPrev.incoming_longitudinal hT hp hZ.snd hm hc₀ hm₀ hi hiPar
  obtain ⟨Rt,hRt,hRate,hRead⟩ :=
    ClosedProfileStepEquations.projected_transport hStep hZ hm hm₀ hMove hL hP hPar hMean hSource
  exact ⟨before,L,κ,Rt,hPrev,hFinal,hInit,hRt,hRate,hRead⟩

end ChaplyginBlowup.Seed
