import ChaplyginBlowup.AcousticMassAdjointC1
import ChaplyginBlowup.JacobiMaterialSources
import ChaplyginBlowup.NormalisedMaterialGraphC1

/-! The ordinary and two-source weak forms describe the same Jacobi
displacement after the acoustic material derivative is recovered. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 25000000 in
theorem solvesJacobiLabel_of_acoustic_materialAdjoint_closedRates {T c C : ℝ} (hT : 0 < T)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContinuousOn X (slabInterior T))
    (hY : ContDiffOn ℝ 1 Y (slabInterior T))
    (hv : ContinuousOn v (slabInterior T))
    (hDiv : ContinuousOn (spatialDivergence v) (slabInterior T))
    (hρ : ContDiffOn ℝ 1 ρ (slabInterior T))
    (hγ : ContinuousOn (relativeMassResidual ρ v) (slabInterior T))
    (hwc : ContinuousOn (lagrangianMass X ρ) (slabInterior T))
    (hInvMass : ContDiffOn ℝ 1 (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) (slabInterior T))
    (hODE : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => X (s,a))
      (v (flowLift X (t,a))) (Icc 0 T) (t:ℝ))
    (hRate : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (relativeMassResidual ρ v (flowLift X (t,a))*lagrangianMass X ρ (t,a)) (Icc 0 T) (t:ℝ))
    (hXY : ∀ z ∈ (slabInterior T : Set SpaceTime), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ (slabInterior T : Set SpaceTime), flowLift X (flowLift Y y) = y)
    (hw : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hc : 0 < c)
    (hC : ∀ y ∈ (slabInterior T : Set SpaceTime), c ≤ ρ y ∧ ρ y ≤ C)
    (hγb : MemLp (relativeMassResidual ρ v) ⊤ (slabMassMeasure T ρ))
    (m : MassSpatialFamily T X v ρ) (M Γ : SlabEndomorphism T)
    (hM : ∀ u : TimeL2 T SpatialL2, (M u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.normalise t (u t))
    (hΓ : ∀ u : TimeL2 T SpatialL2, (Γ u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.halfResidual t (u t))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ u : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L u t a = pullNormalised X ρ u (t,a))
    {G G₀ G₁ : MassSlabL2 T ρ} {z : Graph T SpatialL2}
    (hz : solvesJacobiLabel X v ρ b G 0 z)
    (hEq : ∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪G₁ y,materialDerivative v (φ : SpaceTime → Space) y+
        spatialDivergence v y • φ y⟫ ∂slabVolume T)+
      (∫ y, ⟪(G-G₀ : MassSlabL2 T ρ) y,φ y⟫ ∂slabVolume T) = 0) :
    solvesJacobiLabel X v ρ b G₀ G₁ z ∧
      WithLp.toLp 2 (L G₁,L (G-G₀)+Γ (L G₁)) ∈ H1 (E := SpatialL2) T := by
  let γ := relativeMassResidual ρ v
  let DG := G-G₀
  let F (y : SpaceTime) : Space := DG y+(γ y/2) • G₁ y
  let u := L G₁
  let d := L DG+Γ u
  have hMass : EqOn (materialDerivative v ρ) (fun y => (γ y-spatialDivergence v y)*ρ y) (slabInterior T) :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hc.trans_le (hC y hy).1).ne'
  have ha : MemLp (fun y => γ y/2) ⊤ (slabMassMeasure T ρ) := by
    simpa only [γ,div_eq_mul_inv,mul_comm] using hγb.const_mul ((2:ℝ)⁻¹)
  have hF : MemLp F 2 (slabMassMeasure T ρ) := (Lp.memLp DG).add ((Lp.memLp G₁).smul ha)
  have hPhi {φ : SpaceTime → Space} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ)
      (hS : tsupport φ ⊆ slabInterior T) :
      (∫ y, ⟪G₁ y,materialDerivative v φ y+(γ y/2) • φ y⟫
          ∂slabMassMeasure T ρ)+(∫ y, ⟪F y,φ y⟫ ∂slabMassMeasure T ρ) = 0 :=
    weak_materialEquation_halfResidual_of_volumeAdjoint_contDiffOne hv hDiv hγ hγb hρ hc hC hMass
      (Lp.memLp G₁) (Lp.memLp DG) hEq hφ hK hS
  have hd : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), d t a = pullNormalised X ρ F (t,a) := by
    filter_upwards [hΓ u,hL DG,hL G₁,Lp.coeFn_add (L DG) (Γ u),ae_restrict_mem measurableSet_Ioc]
      with t ht hDG hG₁ hadd hTime
    change d t = L DG t+(Γ u) t at hadd
    rw [hadd,show Γ u t = m.halfResidual t (u t) from ht]
    filter_upwards [hDG,hG₁,m.halfResidual_ae t (Ioc_subset_Icc_self hTime) (u t),
      Lp.coeFn_add (L DG t) (m.halfResidual t (u t))] with a hda hga hΓa ha
    change (L DG t+m.halfResidual t (u t)) a =
      L DG t a+m.halfResidual t (u t) a at ha
    rw [ha,hda,hΓa,show u t a = pullNormalised X ρ G₁ (t,a) from hga]
    simp only [pullNormalised,halfMassResidualCoefficient,smul_apply,one_apply_eq_self,F,smul_add,smul_smul,γ]
    rw [mul_comm (relativeMassResidual ρ v (flowLift X (t,a))/2)]
  have hGraph := normalisedGraph_of_weak_materialEquation_contDiffOne hT hX hY hv hγ hwc hInvMass
    hODE hRate hXY hYX hw hpres (fun y hy => (hC y hy).2) (Lp.memLp G₁) hF u d (hL G₁) hd
    (fun {_} hφ hK hS => hPhi hφ hK hS)
  have hG : G = G₀+DG := by dsimp only [DG]; abel
  exact ⟨solvesJacobiLabel_of_material_split hT m M Γ hM hΓ L hL hG hGraph hz,hGraph⟩

end ChaplyginBlowup.Acoustic
