import ChaplyginBlowup.JacobiKinematics
import ChaplyginBlowup.AcousticMaterialGradient
import ChaplyginBlowup.AcousticCoupledStrong
import ChaplyginBlowup.AcousticWeightedForces

/-! Material derivatives of the skew coefficient and of the fixed
spatial weight in the differentiated acoustic forcing. -/

noncomputable section

open Set InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem spatialHessian_adjoint_eq {O : Set SpaceTime} (hO : IsOpen O)
    {h : SpaceTime → ℝ} (hh : ContDiffOn ℝ ∞ h O) {z : SpaceTime} (hz : z ∈ O) :
    (velocityJacobian (spatialGradient h) z).adjoint =
      velocityJacobian (spatialGradient h) z := by
  let g := spatialGradient h
  let M := velocityJacobian g z
  have hg := spatialGradient_contDiffOn hO hh
  have hgz := (hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have he (x y : Space) : ⟪M x,y⟫ = directional (0,x) (directional (0,y) h) z := by
    let L : Space →L[ℝ] ℝ := (innerSL ℝ (E := Space)).flip y
    have hp : EqOn (L ∘ g) (directional (0,y) h) O := by
      intro w hw
      exact spatialGradient_inner ((hh.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)) y
    change L (velocityJacobian g z x) = _
    rw [velocityJacobian_apply hgz,← directional_map L (0,x) hgz]
    exact directional_congr hO (0,x) hp hz
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  change ⟪M.adjoint x,y⟫ = ⟪M x,y⟫
  rw [adjoint_inner_left,← real_inner_comm x (M y),he y x,he x y]
  exact directional_comm hO (0,y) (0,x) hh hz

set_option maxHeartbeats 7300000 in
theorem materialDerivative_velocitySkew_of_residual {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} {h : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v O) (hh : ContDiffOn ℝ ∞ h O) :
    let e (z : SpaceTime) := materialDerivative v v z+spatialGradient h z
    EqOn (materialDerivative v (velocitySkew v)) (fun z =>
      -(velocityJacobian v z*velocitySkew v z)-velocitySkew v z*(velocityJacobian v z).adjoint+
        velocityJacobian e z-(velocityJacobian e z).adjoint) O := by
  intro e z hz
  let M := velocityJacobian v
  let A : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let H := velocityJacobian (spatialGradient h) z
  let B := velocityJacobian e z
  let d : SpaceTime := (1,v z)
  have hM := velocityJacobian_contDiffOn hO hv
  have hMA : ContDiffOn ℝ ∞ (A ∘ M) O := A.contDiff.comp_contDiffOn hM
  have hDv := materialDerivative_contDiffOn hO hv hv
  have hGh := spatialGradient_contDiffOn hO hh
  have hE : ContDiffOn ℝ ∞ e O := hDv.add hGh
  have hB : B = velocityJacobian (materialDerivative v v) z+H := by
    apply ContinuousLinearMap.ext
    intro x
    have hd {f : SpaceTime → Space} (hf : ContDiffOn ℝ ∞ f O) :=
      (hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    change velocityJacobian e z x = velocityJacobian (materialDerivative v v) z x+H x
    calc
      velocityJacobian e z x = directional (0,x) e z := velocityJacobian_apply (hd hE) x
      _ = directional (0,x) (materialDerivative v v) z+directional (0,x) (spatialGradient h) z :=
        orderedDerivative_add hO [(0,x)] hDv hGh hz
      _ = _ := congrArg₂ (fun a b : Space => a+b)
        (velocityJacobian_apply (hd hDv) x).symm (velocityJacobian_apply (hd hGh) x).symm
  have hDM : materialDerivative v M z = B-M z*M z-H := by
    rw [hB,velocityJacobian_materialDerivative hO hv hz]
    abel
  have hH : H.adjoint = H := spatialHessian_adjoint_eq hO hh hz
  have hAdj : (materialDerivative v M z).adjoint =
      B.adjoint-(M z).adjoint*(M z).adjoint-H := by
    change A (materialDerivative v M z) = _
    rw [hDM,map_sub,map_sub]
    change B.adjoint-(M z*M z).adjoint-H.adjoint = _
    rw [show (M z*M z).adjoint = (M z).adjoint*(M z).adjoint from adjoint_comp _ _,hH]
  have h₁ := orderedDerivative_sub hO [d] hM hMA hz
  change materialDerivative v (velocitySkew v) z =
    materialDerivative v M z-directional d (A ∘ M) z at h₁
  rw [h₁,directional_map A d ((hM.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
  change materialDerivative v M z-(materialDerivative v M z).adjoint =
    -(M z*(M z-(M z).adjoint))-(M z-(M z).adjoint)*(M z).adjoint+B-B.adjoint
  rw [hAdj,hDM,mul_sub,sub_mul,neg_sub]
  abel

theorem materialDerivative_weightDrift {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v O) (a : ℝ) {R : ℝ} (hR : 0 < R) :
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    EqOn (materialDerivative v (fun z => ⟪v z,g z⟫))
      (fun z => ⟪materialDerivative v v z,g z⟫+⟪v z,materialDerivative v g z⟫) O := by
  intro g z hz
  have hV := (hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ g z :=
    ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).differentiable (by simp) z
  unfold materialDerivative
  rw [(hV.hasFDerivAt.inner ℝ hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply]
  exact add_comm _ _

theorem materialDerivative_conjugatingLogGradient (a : ℝ) {R : ℝ} (hR : 0 < R)
    (v : SpaceTime → Space) (z : SpaceTime) :
    materialDerivative v (fun w : SpaceTime => conjugatingLogGradient a R w.2) z =
      fderiv ℝ (conjugatingLogGradient a R) z.2 (v z) := by
  have hG := ((conjugatingLogGradient_contDiff a hR).differentiable (by simp) z.2).hasFDerivAt
  have h := hG.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  change fderiv ℝ (conjugatingLogGradient a R ∘ Prod.snd) z (1,v z) = _
  rw [h.fderiv]
  rfl

set_option maxHeartbeats 4100000 in
/-- The derivative of the actual conjugated skew coefficient retains
the momentum residual. This is the coefficient in the source split
in (weighted-unified-G). -/
theorem materialDerivative_weightedSkew_of_residual {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} {h : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v O) (hh : ContDiffOn ℝ ∞ h O)
    (a : ℝ) {R : ℝ} (hR : 0 < R) :
    let e (z : SpaceTime) := materialDerivative v v z+spatialGradient h z
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let b (z : SpaceTime) := ⟪v z,g z⟫
    let C (z : SpaceTime) := velocitySkew v z-b z • (1:Space →L[ℝ] Space)
    EqOn (materialDerivative v C) (fun z =>
      -(velocityJacobian v z*velocitySkew v z)-velocitySkew v z*(velocityJacobian v z).adjoint+
        velocityJacobian e z-(velocityJacobian e z).adjoint-
        (⟪e z-spatialGradient h z,g z⟫+⟪v z,materialDerivative v g z⟫) •
          (1:Space →L[ℝ] Space)) O := by
  intro e g b C z hz
  have hG : ContDiffOn ℝ ∞ g O := ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ b O := hv.inner ℝ hG
  have hb : DifferentiableAt ℝ b z :=
    (hB.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  let d : SpaceTime := (1,v z)
  have hScalar : directional d (fun y => b y • (1:Space →L[ℝ] Space)) z =
      materialDerivative v b z • (1:Space →L[ℝ] Space) := by
    unfold directional materialDerivative
    rw [fderiv_smul_const hb (1:Space →L[ℝ] Space),smulRight_apply] <;> rfl
  have hSplit := orderedDerivative_sub hO [d] (velocitySkew_contDiffOn hO hv)
    (hB.smul (contDiffOn_const (c := (1:Space →L[ℝ] Space)))) hz
  change materialDerivative v C z = materialDerivative v (velocitySkew v) z-
    directional d (fun y => b y • (1:Space →L[ℝ] Space)) z at hSplit
  have hSkew := materialDerivative_velocitySkew_of_residual hO hv hh hz
  have hDrift := materialDerivative_weightDrift hO hv a hR hz
  change materialDerivative v b z =
    ⟪materialDerivative v v z,g z⟫+⟪v z,materialDerivative v g z⟫ at hDrift
  have hVel : materialDerivative v v z = e z-spatialGradient h z := by dsimp only [e]; abel
  rw [hSplit,hScalar,hDrift,hVel]
  exact congrArg (fun B : Space →L[ℝ] Space =>
    B-(⟪e z-spatialGradient h z,g z⟫+⟪v z,materialDerivative v g z⟫) •
      (1:Space →L[ℝ] Space)) hSkew

set_option maxHeartbeats 6500000 in
/-- The time rate obtained from the actual conservative mass equation
has exactly the lower-order source in the weighted Bessel splitting. -/
theorem weightedAcoustic_massMaterialRemainder_eq (a R : ℝ)
    {c f γ : SpaceTime → ℝ} {v u : SpaceTime → Space} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hc₀ : c z ≠ 0)
    (hγ : γ z = spatialDivergence v z-materialDerivative v c z/c z)
    (p : ℝ) (q : Space) :
    let g := conjugatingLogGradient a R z.2
    let χ := conjugatingWeight a R z.2
    let M := weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p,q)
    c z*M+timePartial c z*p-⟪spatialGradient c z,vectorFlux (c z) (v z) q p⟫-
        spatialDivergence v z*(c z*p) =
      (c z)⁻¹*χ*f z-⟪g,u z⟫-⟪g,q⟫-(c z)⁻¹*⟪spatialGradient c z,q⟫+
        (⟪v z,g⟫+γ z)*(c z*p) := by
  intro g χ M
  dsimp only [M]
  rw [weightedScalarOperator_apply,weightedScalarBase,conjugatingScalarSource,
    vectorFlux,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hγ,
    materialDerivative_scalar hc,real_inner_comm (v z) (spatialGradient c z)]
  dsimp only [g,χ]
  field_simp [hc₀] <;> ring

set_option maxHeartbeats 7800000 in
theorem weightedJacobi_force_material_split {O : Set SpaceTime} (hO : IsOpen O)
    (a : ℝ) {R : ℝ} (hR : 0 < R) {v F q A Q : SpaceTime → Space}
    {s B S : SpaceTime → ℝ} (hv : ContDiffOn ℝ ∞ v O)
    (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O)
    (hq : EqOn q (fun z => -materialDerivative v A z+Q z) O)
    (hs : EqOn s (fun z => -materialDerivative v B z+S z) O) :
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let K (z : SpaceTime) := velocitySkew v z - ⟪v z,g z⟫ • (1:Space →L[ℝ] Space)
    let G₁ (z : SpaceTime) := K z (A z)+B z • g z
    let G₀ (z : SpaceTime) := conjugatingWeight a R z.2 • F z -
      materialDerivative v K z (A z) - K z (Q z) -
      B z • materialDerivative v g z-S z • g z
    EqOn (fun z => conjugatingWeight a R z.2 • F z-K z (q z)-s z • g z)
      (fun z => G₀ z+materialDerivative v G₁ z) O := by
  intro g K G₁ G₀ z hz
  have hG : ContDiffOn ℝ ∞ g O := ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).contDiffOn
  have hK : ContDiffOn ℝ ∞ K O :=
    (velocitySkew_contDiffOn hO hv).sub ((hv.inner ℝ hG).smul contDiffOn_const)
  have hKA : ContDiffOn ℝ ∞ (fun w => K w (A w)) O := hK.clm_apply hA
  have hBg : ContDiffOn ℝ ∞ (fun w => B w • g w) O := hB.smul hG
  have h₁ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {f : SpaceTime → Y} (hf : ContDiffOn ℝ ∞ f O) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  let d : SpaceTime := (1,v z)
  have hKA' : directional d (fun w => K w (A w)) z =
      materialDerivative v K z (A z)+K z (materialDerivative v A z) :=
    directional_clm_apply (a := K) (u := A) (z := z)
      (h₁ (Space →L[ℝ] Space) hK) (h₁ Space hA) d
  have hBg' : directional d (fun w => B w • g w) z =
      B z • materialDerivative v g z+materialDerivative v B z • g z := by
    rw [directional,fderiv_fun_smul (h₁ _ hB) (h₁ _ hG),add_apply,smul_apply,smulRight_apply]
    rfl
  have hDer : materialDerivative v G₁ z =
      materialDerivative v K z (A z)+K z (materialDerivative v A z)+
      (B z • materialDerivative v g z+materialDerivative v B z • g z) := by
    have h := orderedDerivative_add hO [d] hKA hBg hz
    change materialDerivative v G₁ z =
      directional d (fun w => K w (A w)) z+directional d (fun w => B w • g w) z at h
    rwa [hKA',hBg'] at h
  change conjugatingWeight a R z.2 • F z-K z (q z)-s z • g z = G₀ z+materialDerivative v G₁ z
  rw [hq hz,hs hz,hDer]
  simp only [G₀,map_add,map_neg,add_smul,neg_smul]
  abel

end ChaplyginBlowup.Acoustic
