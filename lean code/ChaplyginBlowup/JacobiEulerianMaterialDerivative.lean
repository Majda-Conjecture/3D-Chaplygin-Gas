import ChaplyginBlowup.AcousticMassAdjointTest
import ChaplyginBlowup.JacobiOrdinaryExistence
import ChaplyginBlowup.NormalisedMaterialEquation

/-! Identify the physical displacement rate in the original weak
material equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 14500000 in
/-- The Eulerian displacement rate is its actual weak material
derivative with respect to the mass measure. -/
theorem OrdinaryJacobiSolution.weak_materialDerivative_displacement {T C : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hPos : ∀ z ∈ U, 0 < ρ z)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUslab : (slabInterior T : Set SpaceTime) ⊆ U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hPres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hC : ∀ z ∈ (slabInterior T : Set SpaceTime), ρ z ≤ C)
    (m : MassSpatialFamily T X v ρ)
    {G : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ b G)
    (hγb : MemLp (relativeMassResidual ρ v) ∞ (slabMassMeasure T ρ))
    (ψ : 𝓓(slabInterior T,Space)) :
    let μ := slabMassMeasure T ρ
    let γ := relativeMassResidual ρ v
    let ξ := S.kinematics.ξ
    let F (z : SpaceTime) := S.kinematics.Dξ z-γ z • ξ z
    (∫ z, ⟪ξ z,materialDerivative v (ψ : SpaceTime → Space) z+γ z • ψ z⟫ ∂μ)+
      (∫ z, ⟪F z,ψ z⟫ ∂μ) = 0 := by
  intro μ γ ξ F
  let M := S.massScaling
  let z := S.displacement
  let P := M z.fst
  let Q := M z.snd
  let a (y : SpaceTime) := γ y/2
  let r (y : SpaceTime) := S.kinematics.Dξ y-a y • ξ y
  have ha : MemLp a ∞ μ := by
    simpa only [a,div_eq_mul_inv,mul_comm] using hγb.const_mul ((2:ℝ)⁻¹)
  have hξ : MemLp (ξ : SpaceTime → Space) 2 μ := Lp.memLp _
  letI : ENNReal.HolderTriple ∞ (2:ℝ≥0∞) 2 := ⟨by simp⟩
  have haξ : MemLp (fun y => a y • ξ y) 2 μ := by
    change MemLp (a • (ξ : SpaceTime → Space)) 2 μ
    exact hξ.smul (r := 2) ha
  have hr : MemLp r 2 μ := (Lp.memLp S.kinematics.Dξ).sub haξ
  obtain ⟨M',hM'⟩ := exists_timeOperator_action m.normalise m.normalise_continuous
  have hAct : ActsAsSlabCoefficient M' (massNormalisationCoefficient X ρ) :=
    actsAsSlabCoefficient_of_timeAction hM' m.normalise_ae
  have hM : M' = M := slabCoefficient_unique hAct S.massScaling_rep
  rw [hM] at hM'
  obtain ⟨Γ,hΓ⟩ := exists_timeOperator_action m.halfResidual m.halfResidual_continuous
  have hΓ' : ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ) :=
    actsAsSlabCoefficient_of_timeAction hΓ m.halfResidual_ae
  let w : Graph T SpatialL2 := WithLp.toLp 2 (P,Q-Γ P)
  let w₀ : H10 (E := SpatialL2) T :=
    ⟨w,massNormalisedGraph_mem_H10 hT m M Γ hM' hΓ S.displacement_equation.1.1⟩
  have hd : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      w.snd t x = pullNormalised X ρ r (t,x) := by
    filter_upwards [S.kinematics.ξ_pullback,S.kinematics.Dξ_pullback,hΓ' P,Lp.coeFn_sub Q (Γ P)]
      with t hP hQ hΓa hSub
    change w.snd t = Q t-Γ P t at hSub
    rw [hSub]
    filter_upwards [hP,hQ,hΓa,Lp.coeFn_sub (Q t) (Γ P t)] with x hp hq hΓx hx
    change P t x = pullNormalised X ρ ξ (t,x) at hp
    change Q t x = pullNormalised X ρ S.kinematics.Dξ (t,x) at hq
    rw [show (Q t-Γ P t) x = Q t x-Γ P t x from hx,hq,hΓx,hp]
    simp only [pullNormalised,r,a,γ,halfMassResidualCoefficient,smul_apply,one_apply_eq_self,
      smul_sub,smul_smul]
    rw [mul_comm (relativeMassResidual ρ v (flowLift X (t,x))/2)]
  have hγ := relativeMassResidual_contDiffOn hU hρ hv (fun y hy => (hPos y hy).ne')
  have hMass : EqOn (materialDerivative v ρ) (fun y => (γ y-spatialDivergence v y)*ρ y) U :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hPos y hy).ne'
  have hWeak := weak_materialEquation_of_normalisedGraph hT hO hU hX hv hρ hγ hMap hFlow hMass
    hSlab hUslab hw hPres hC hξ hr (H10InH1 T w₀) S.kinematics.ξ_pullback hd ψ
  let d (y : SpaceTime) := materialDerivative v (ψ : SpaceTime → Space) y+a y • ψ y
  let J (y : SpaceTime) := ⟪a y • ξ y,ψ y⟫
  have hψ := memLp_slabMass_of_compactSupport hC ψ.contDiff.continuous ψ.hasCompactSupport
  obtain ⟨hc,hSupp⟩ := halfResidualDerivative_test (hv.mono hUslab) (hγ.mono hUslab) ψ
  have hdψ : MemLp d 2 μ := memLp_slabMass_of_compactSupport hC hc.continuous hSupp
  have hTest := integrable_inner_of_memLp hξ hdψ
  have hRate := integrable_inner_of_memLp hr hψ
  have hJ : Integrable J μ := integrable_inner_of_memLp haξ hψ
  have hAdd (y : SpaceTime) :
      ⟪ξ y,materialDerivative v (ψ : SpaceTime → Space) y+γ y • ψ y⟫ = ⟪ξ y,d y⟫+J y := by
    simp only [d,J,inner_add_right,real_inner_smul_left,real_inner_smul_right,a]
    ring
  have hSub (y : SpaceTime) : ⟪F y,ψ y⟫ = ⟪r y,ψ y⟫-J y := by
    have hF : F y = r y-a y • ξ y := by
      dsimp only [F,r]
      rw [sub_sub,← add_smul,show a y+a y = γ y by dsimp only [a]; ring]
    rw [hF,inner_sub_left]
  change (∫ y, ⟪ξ y,d y⟫ ∂μ)+(∫ y, ⟪r y,ψ y⟫ ∂μ) = 0 at hWeak
  simp only [hAdd,hSub,integral_add hTest hJ,integral_sub hRate hJ]
  linarith only [hWeak]

end ChaplyginBlowup.Acoustic
