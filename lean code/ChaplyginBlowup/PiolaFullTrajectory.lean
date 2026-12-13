import ChaplyginBlowup.PiolaJacobiAmbientProjection
import ChaplyginBlowup.LagrangianMovingProjection
import ChaplyginBlowup.JacobiSlabKinematics

/-! Identifying the restricted Piola graph with the full-space projected equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open Acoustic Variational

set_option maxHeartbeats 2100000 in
theorem exists_ambientPiolaMassFlow {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ) :
    ∃ U : SlabEndomorphism T,
      ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ) ∧
      (∀ q : TimeL2 T SpatialL2, (U q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
        fun t => m.normalise t (f.forward t (q t))) := by
  let F (t : ℝ) := (m.normalise t).comp (f.forward t)
  have hF : ContinuousOn F (Icc 0 T) := m.normalise_continuous.clm_comp f.forward_continuous
  obtain ⟨U,hU⟩ := exists_timeOperator_action F hF
  refine ⟨U,actsAsSlabCoefficient_of_timeAction hU ?_,hU⟩
  intro t ht u
  filter_upwards [f.forward_ae t ht u, m.normalise_ae t ht (f.forward t u)] with a hf hm
  change m.normalise t (f.forward t u) a = massScaledFlowJacobian X ρ (t,a) (u a)
  rw [hm,hf]
  simp only [massScaledFlowJacobian,massNormalisationCoefficient,smul_apply,one_apply_eq_self]

set_option maxHeartbeats 2800000 in
theorem ambientPiolaMassFlow_comp_subtype {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (U : SlabEndomorphism T) (W : TimeL2 T PiolaSolenoidal →L[ℝ] TimeL2 T SpatialL2)
    (hU : ∀ q : TimeL2 T SpatialL2, (U q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.normalise t (f.forward t (q t)))
    (hW : ∀ q : TimeL2 T PiolaSolenoidal, (W q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => movingVelocityRange f m t (q t)) :
    W = U.comp (PiolaSolenoidal.subtypeL.compLpL 2 (timeMeasure T)) := by
  apply ContinuousLinearMap.ext
  intro q
  let j := PiolaSolenoidal.subtypeL.compLpL 2 (timeMeasure T)
  change W q = U (j q)
  apply Lp.ext
  filter_upwards [hW q,hU (j q),PiolaSolenoidal.subtypeL.coeFn_compLpL q] with t h₁ h₂ h₃
  change j q t = (q t : SpatialL2) at h₃
  rw [h₁,h₂,h₃]
  rfl

set_option maxHeartbeats 8800000 in
/-- The same Piola derivative, embedded in the ambient real (L^2), solves
the intersection-projected equation. -/
theorem restrictedPiolaTests_give_ambientEquation {T : ℝ} (hT : 0 < T)
    (U J B : SlabEndomorphism T) (W : TimeL2 T PiolaSolenoidal →L[ℝ] TimeL2 T SpatialL2)
    (hW : W = U.comp (PiolaSolenoidal.subtypeL.compLpL 2 (timeMeasure T)))
    (g₀ g₁ : TimeL2 T SpatialL2) (η : Graph T PiolaSolenoidal) (hη : η ∈ H10 (E := PiolaSolenoidal) T)
    (hWeak : let u := W η.snd
      let F := g₀ - J.adjoint g₁ - (J - J.adjoint - B) u
      ∀ θ : Graph T PiolaSolenoidal, θ ∈ H10 (E := PiolaSolenoidal) T →
        ⟪u - g₁,W θ.snd⟫ + ⟪F,W θ.fst⟫ = 0) :
    let q := (mapGraph T PiolaSolenoidal.subtypeL η).snd
    let V := meanZeroTimeSubspace hT.le PiolaSolenoidal
    q ∈ V ∧ V.starProjection (piolaJacobiOperator hT.le U J B q) =
      V.starProjection (piolaJacobiSource hT.le U J g₀ g₁) := by
  intro q V
  let z := mapGraph T PiolaSolenoidal.subtypeL η
  have hz : z ∈ H10 (E := SpatialL2) T := mapGraph_mem_H10 T PiolaSolenoidal.subtypeL hη
  have hZ : z.fst ∈ timeSubspace PiolaSolenoidal T := by
    apply (mem_timeSubspace_iff PiolaSolenoidal z.fst).mpr
    have h := PiolaSolenoidal.subtypeL.coeFn_compLpL (p := 2) (μ := timeMeasure T) η.fst
    rw [← mapGraph_fst T PiolaSolenoidal.subtypeL η] at h
    filter_upwards [h] with t ht
    change z.fst t = (η.fst t : SpatialL2) at ht
    rw [ht]
    exact (η.fst t).property
  have hVel : W η.snd = U z.snd := by
    rw [hW,comp_apply,mapGraph_snd]
  have hTests (θ : Graph T SpatialL2) (hθ : θ ∈ H10 (E := SpatialL2) T)
      (hS : θ.fst ∈ timeSubspace PiolaSolenoidal T) :
      ⟪U z.snd - g₁,U θ.snd⟫ +
        ⟪g₀ - J.adjoint g₁ - (J - J.adjoint - B) (U z.snd),U θ.fst⟫ = 0 := by
    obtain ⟨θ',hθ',hEq⟩ := exists_H10_submodule_graph hT PiolaSolenoidal θ hθ
      ((mem_timeSubspace_iff PiolaSolenoidal θ.fst).mp hS)
    have ha := congrArg (fun z : Graph T SpatialL2 => z.fst) hEq
    have hb := congrArg (fun z : Graph T SpatialL2 => z.snd) hEq
    have h₁ : W θ'.fst = U θ.fst := by
      change (mapGraph T PiolaSolenoidal.subtypeL θ').fst = θ.fst at ha
      rw [mapGraph_fst] at ha
      rw [hW,comp_apply,ha]
    have h₂ : W θ'.snd = U θ.snd := by
      change (mapGraph T PiolaSolenoidal.subtypeL θ').snd = θ.snd at hb
      rw [mapGraph_snd] at hb
      rw [hW,comp_apply,hb]
    have h := hWeak θ' hθ'
    simpa only [hVel,h₁,h₂] using h
  exact piolaJacobiOperator_eq_meanZeroTimeProjection hT PiolaSolenoidal U J B g₀ g₁ z ⟨hz,hZ⟩ hTests

end ChaplyginBlowup.TimeSobolev
