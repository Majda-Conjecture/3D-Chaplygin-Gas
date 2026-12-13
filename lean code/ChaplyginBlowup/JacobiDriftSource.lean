import ChaplyginBlowup.JacobiLabelForms
import ChaplyginBlowup.JacobiLabelExistence
import ChaplyginBlowup.JacobiOrdinarySolution
import ChaplyginBlowup.JacobiOrdinaryExistenceKinematics
import ChaplyginBlowup.JacobiPhysicalDifference
import ChaplyginBlowup.NormalisedSlabCoefficient
import ChaplyginBlowup.SlabPointwiseAlgebra

/-! A drift term in the ordinary force can be moved to the Jacobi
operator without changing the actual endpoint displacement or velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace Distributions ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz

set_option maxHeartbeats 7900000 in
theorem solvesJacobiLabel_of_drift_source {T : ℝ} {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (M K B J : SlabEndomorphism T)
    (hM : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      M u t a = massScaleLabelPath X ρ u t a)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hB : ActsAsSlabCoefficient B (fun z => b (flowLift X z) • (1:Space →L[ℝ] Space)))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ G : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L G t a = pullNormalised X ρ G (t,a))
    {G₀ G : MassSlabL2 T ρ} {z : Graph T SpatialL2}
    (h : solvesJacobiLabel X v ρ 0 G₀ 0 z)
    (hForce : L G₀ = L G+B (M z.snd-J (M z.fst))) :
    solvesJacobiLabel X v ρ b G 0 z := by
  let C := B.comp J
  have hOp (u : TimeL2 T SpatialL2) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      K u t a = jacobiCurvature ρ v y (u t a) ∧
        B u t a = b y • u t a ∧ C u t a = b y • velocityJacobian v y (u t a) := by
    filter_upwards [hK u,hB u,hJ u,hB (J u)] with t hkt hbt hjt hBjt
    filter_upwards [hkt,hbt,hjt,hBjt] with a hk hb hj hbj
    exact ⟨hk,by simpa only [smul_apply,one_apply_eq_self] using hb,
      by simpa only [C,comp_apply,smul_apply,one_apply_eq_self,hj,Function.comp_apply] using hbj⟩
  have hZ : ActsAsSlabCoefficient (0 : SlabEndomorphism T) (0 : SpaceTime → Space →L[ℝ] Space) := by
    change ActsAsSlabCoefficient (0 : SlabEndomorphism T) (fun _ : SpaceTime => (0 : Space →L[ℝ] Space))
    simpa only [sub_self] using slabCoefficient_sub hB hB
  have hOp₀ (u : TimeL2 T SpatialL2) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      K u t a = jacobiCurvature ρ v y (u t a) ∧
        (0 : SlabEndomorphism T) u t a = (0 : SpaceTime → ℝ) y • u t a ∧
        (0 : SlabEndomorphism T) u t a = (0 : SpaceTime → ℝ) y • velocityJacobian v y (u t a) := by
    filter_upwards [hK u,hZ u] with t hkt hzt
    filter_upwards [hkt,hzt] with a ha hza
    simp only [Pi.zero_apply,zero_smul,zero_apply] at hza ⊢
    exact ⟨ha,hza,hza⟩
  refine ⟨h.1,?_⟩
  intro w hw
  let V : Submodule ℝ (Graph T SpatialL2) := ⊤
  let Z : V := ⟨z,Submodule.mem_top⟩
  let W : V := ⟨w,Submodule.mem_top⟩
  have hSrc (F : MassSlabL2 T ρ) : jacobiLabelSources X ρ F 0 w = -⟪L F,M w.fst⟫ := by
    have hPair := labelPairing_eq_inner
      (show ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        L F t a = Real.sqrt (lagrangianMass X ρ (t,a)) • F (flowLift X (t,a)) from hL F)
      (hM w.fst)
    simp only [jacobiLabelSources,hPair,Pi.zero_apply,smul_zero]
    simp [labelPairing]
  have hBase : jacobiForm V M K 0 0 Z W = -⟪L G₀,M w.fst⟫ :=
    (jacobiLabelForm_eq V M K 0 0 hM hOp₀ Z W).symm.trans ((h.2 w hw).trans (hSrc G₀))
  have hDiff : jacobiForm V M K B C Z W =
      jacobiForm V M K 0 0 Z W+⟪B (M z.snd-J (M z.fst)),M w.fst⟫ := by
    simp only [jacobiForm_apply,massValue_apply,massDerivative_apply,Z,W,Submodule.coe_mk,
      zero_apply,inner_zero_left,add_zero,sub_zero,C,comp_apply,map_sub,inner_sub_left]
    ring
  rw [jacobiLabelForm_eq V M K B C hM hOp Z W,hDiff,hBase,hForce,inner_add_left,hSrc]
  ring

theorem IsOrdinaryJacobiMomentum.of_drift_source {T : ℝ} {v : SpaceTime → Space}
    {ρ b : SpaceTime → ℝ} {G₀ G u π : SpaceTime → Space}
    (h : IsOrdinaryJacobiMomentum (T := T) v ρ 0 G₀ u π)
    (hForce : G₀ =ᵐ[slabMassMeasure T ρ] fun z => G z+b z • u z) :
    IsOrdinaryJacobiMomentum (T := T) v ρ b G u π := by
  intro ψ
  refine (h ψ).trans (integral_congr_ae ?_)
  filter_upwards [hForce] with z hz
  rw [hz]
  congr 1
  simp only [Pi.zero_apply,zero_smul,sub_zero,sub_apply,smul_apply,one_apply_eq_self]
  abel

set_option maxHeartbeats 10900000 in
theorem OrdinaryJacobiSolution.with_drift_source {T : ℝ} {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    {G₀ : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ 0 G₀)
    (hPres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hWp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ G : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L G t a = pullNormalised X ρ G (t,a))
    (K B J : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hB : ActsAsSlabCoefficient B (fun z => b (flowLift X z) • (1:Space →L[ℝ] Space)))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hV : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ))
    (hb : MemLp (fun z => b z • (1:Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ)) :
    ∃ G : MassSlabL2 T ρ, (G : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ]
        (fun z => G₀ z-b z • S.velocity z) ∧
      solvesJacobiLabel X v ρ b G 0 S.displacement ∧
      IsOrdinaryJacobiMomentum (T := T) v ρ b G S.velocity S.pressureGradient ∧
      ordinaryJacobiPressureForcing v ρ b G S.velocity =ᵐ[slabMassMeasure T ρ]
        ordinaryJacobiPressureForcing v ρ 0 G₀ S.velocity := by
  let μ := slabMassMeasure T ρ
  let V := operatorFieldOnL2 μ (hV.toLp (velocityJacobian v))
  let A (z : SpaceTime) := b z • (1:Space →L[ℝ] Space)
  let D := operatorFieldOnL2 μ (hb.toLp A)
  let G := G₀-D S.velocity
  let W := S.kinematics
  have hOp {a : SpaceTime → Space →L[ℝ] Space} (ha : MemLp a ∞ μ) (f : MassSlabL2 T ρ) :
      ∀ᵐ y ∂μ, operatorFieldOnL2 μ (ha.toLp a) f y = a y (f y) := by
    filter_upwards [operatorFieldOnL2_ae μ (ha.toLp a) f,ha.coeFn_toLp] with y h₁ h₂
    exact h₁.trans (congrArg (fun P : Space →L[ℝ] Space => P (f y)) h₂)
  have hVel : S.velocity = W.Dξ - V W.ξ := by
    apply Lp.ext
    filter_upwards [W.velocity_ae,Lp.coeFn_sub W.Dξ (V W.ξ),hOp hV W.ξ] with y h₁ h₂ h₃
    change (W.Dξ-V W.ξ) y = W.Dξ y-(V W.ξ) y at h₂
    change (V W.ξ) y = velocityJacobian v y (W.ξ y) at h₃
    change S.velocity y = (W.Dξ-V W.ξ) y
    rw [h₂,h₃]
    exact h₁
  have hLVel : L S.velocity = S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst) := by
    rw [hVel,map_sub,normalisedSlab_coefficient_apply hPres hWm hWp L hL hV hJ,
      normalisedJacobi_eq_of_pullback L hL W.ξ_pullback,normalisedJacobi_eq_of_pullback L hL W.Dξ_pullback]
  have hForce : L G₀ = L G+B (S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst)) := by
    rw [← hLVel,show L G = L G₀-B (L S.velocity) by
      dsimp only [G,D]
      rw [map_sub,normalisedSlab_coefficient_apply hPres hWm hWp L hL hb hB],
      sub_add_cancel]
  have hM (u : TimeL2 T SpatialL2) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      S.massScaling u t a = massScaleLabelPath X ρ u t a :=
    (S.massScaling_rep u).mono fun _ ht => ht.mono fun _ ha => by
      simpa only [massNormalisationCoefficient,smul_apply,one_apply_eq_self,massScaleLabelPath] using ha
  have hG : (G : SpaceTime → Space) =ᵐ[μ] fun y => G₀ y-b y • S.velocity y := by
    filter_upwards [Lp.coeFn_sub G₀ (D S.velocity), hOp hb S.velocity] with y h₁ h₂
    change G y = G₀ y-(D S.velocity) y at h₁
    change (D S.velocity) y = A y (S.velocity y) at h₂
    rw [h₁,h₂]
    simp only [A,smul_apply,one_apply_eq_self]
  have hG' : (G₀ : SpaceTime → Space) =ᵐ[μ] fun y => G y+b y • S.velocity y :=
    hG.mono fun y hy => by
      change G₀ y = G y+b y • S.velocity y
      rw [hy,sub_add_cancel]
  refine ⟨G,hG,solvesJacobiLabel_of_drift_source S.massScaling K B J hM hK hB hJ L hL
    S.displacement_equation hForce,S.momentum_equation.of_drift_source hG',?_⟩
  filter_upwards [hG] with y hy
  simp only [ordinaryJacobiPressureForcing,hy,add_apply,sub_apply,smul_apply,one_apply_eq_self,
    Pi.zero_apply,zero_smul,add_zero]
  abel

end ChaplyginBlowup.Acoustic
