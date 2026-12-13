import ChaplyginBlowup.WeightedAcousticSymmetricSource
import ChaplyginBlowup.AcousticDriveSymmetricTrace

/-! Identify the symmetrized forcing in the weak energy evolution by
the scalar balance and the unique physical mass projection. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

theorem acousticEnergy_eq_of_components_eq {u v : EnergySpace}
    (hp : acousticScalarL2 u = acousticScalarL2 v)
    (hq : acousticVectorL2 u = acousticVectorL2 v) : u = v := by
  apply Lp.ext
  have hs := (acousticScalarL2_ae u).symm.trans (hp.symm ▸ acousticScalarL2_ae v)
  have ht := (acousticVectorL2_ae u).symm.trans (hq.symm ▸ acousticVectorL2_ae v)
  filter_upwards [hs,ht] with x h₁ h₂
  apply WithLp.ofLp_injective 2
  exact Prod.ext h₁ h₂

set_option maxHeartbeats 11500000 in
theorem acoustic_symmetricForce_eq_projected {T : ℝ} (hT : 0 < T)
    {ρ : ℝ → Space → ℝ} (hρ₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ 1/2)
    (hPath : ContinuousOn (fun t => densityCoefficient (ρ t) (hρ t) (hSmall t)) (Icc 0 T))
    (K : ℝ → EnergySpace →L[ℝ] EnergySpace) (hK : ContinuousOn K (Icc 0 T))
    (U : Trace T EnergySpace) (G X : TimeL2 T EnergySpace)
    {g g₀ : SpaceTime → ℝ} {J j : SpaceTime → Space} {S : Variables ℝ}
    (hG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      G t x = energyPairMap (g (t,x),S.q (t,x)))
    (hX : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      X t x = energyPairMap (g₀ (t,x),J (t,x)))
    (hEq : IsMassSource (timeMeasure T) ρ
      (fun z => J z+j z) S) :
    let u := traceToLp hT.le U
    let P (t : ℝ) := massProjectedAcousticForce (densityCoefficient (ρ t) (hρ t) (hSmall t))
    let hP := massProjectedAcousticForce_continuous.comp_continuousOn hPath
    let R (t : ℝ) := (P t).comp (K t)
    let hR := hP.clm_comp hK
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      g (t,x) = g₀ (t,x)+(K t (u t) x).fst ∧
      j (t,x) = (K t (u t) x).snd) →
    G = boundedL2Multiplier (memLp_top_of_timeContinuousOn hP) X +
      boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) u := by
  intro u P hP R hR hFeedback
  let E := boundedL2Multiplier (memLp_top_of_timeContinuousOn hP) X
  let F := boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) u
  change G = E+F
  apply Lp.ext
  filter_upwards [hG,hX,hEq,hFeedback,Lp.coeFn_add E F,
    boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hP) X,
    boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hR) u]
    with t hgt hxt het hkt hEF hE hF
  obtain ⟨H,e,hSolve,hRaw,hGrad,_⟩ := het
  let A := K t (u t)
  let Y := X t+A
  have hY : ∀ᵐ x ∂(volume : Measure Space), Y x = X t x+A x := Lp.coeFn_add (X t) A
  have hScalar : acousticScalarL2 (G t) = acousticScalarL2 Y := by
    apply Lp.ext
    filter_upwards [acousticScalarL2_ae (G t),acousticScalarL2_ae Y,hgt,hxt,hkt,hY]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁,h₂,h₃,h₆,h₄]
    exact h₅.1
  have hRaw' : acousticVectorL2 Y = H := by
    apply Lp.ext
    filter_upwards [acousticVectorL2_ae Y,hxt,hkt,hY,hRaw] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,h₂,← h₅]
    exact congrArg (fun y : Space => J (t,x)+y) h₃.2.symm
  have hGrad' : acousticVectorL2 (G t) = e.val := by
    apply Lp.ext
    filter_upwards [acousticVectorL2_ae (G t),hgt,hGrad] with x h₁ h₂ h₃
    rw [h₁,h₂]
    exact h₃
  let a := densityCoefficient (ρ t) (hρ t) (hSmall t)
  let e' : gradientSpace (volume : Measure Space) :=
    ⟨normalizedProjection a H,normalized_mem a H⟩
  have hSolve' : SolvesMassEquation (ρ t) H (potentialOf e',e'.val) :=
    (solves_iff_physical (hρ₀ t) (hρ t) (hSmall t) _ _).1 (normalized_solves (potentialOf_mem e'))
  have hUnique := (existsUnique_mass_equation (hρ₀ t) (hρ t) (hSmall t) H).unique hSolve hSolve'
  have ht : G t = P t Y := by
    apply acousticEnergy_eq_of_components_eq
    · rw [massProjectedAcousticForce_scalar]
      exact hScalar
    · rw [massProjectedAcousticForce_vector,hRaw',hGrad']
      exact congrArg Prod.snd hUnique
  change E t = P t (X t) at hE
  change F t = R t (u t) at hF
  change G t = (E+F) t
  rw [ht,show (E+F) t = E t+F t from hEF,hE,hF]
  exact map_add (P t) (X t) A

end ChaplyginBlowup.Acoustic
