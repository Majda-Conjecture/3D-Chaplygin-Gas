import ChaplyginBlowup.SoundNewtonRemainder
import ChaplyginBlowup.AcousticOrderedEquations

/-! This adapts the derivative reflection argument of Alpöge–Buckmaster,
EulerBlowup/S4/Iteration.lean, lemma47_parity_env_auxTw,
d0124689230b58b4f86e7b90ac59de06404b3b6b (Apache-2.0),
to spatial reflection on the Chaplygin spacetime slab. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology

namespace ChaplyginBlowup.Acoustic

def soundSpaceReflect : SpaceTime →L[ℝ] SpaceTime :=
  (ContinuousLinearMap.fst ℝ ℝ Space).prod (-ContinuousLinearMap.snd ℝ ℝ Space)

@[simp] theorem soundSpaceReflect_apply (z : SpaceTime) : soundSpaceReflect z = (z.1,-z.2) := rfl

private theorem soundSpaceReflect_involution (z : SpaceTime) :
    soundSpaceReflect (soundSpaceReflect z) = z := by
  rcases z with ⟨t,x⟩
  simp only [soundSpaceReflect_apply,neg_neg]

private theorem soundReflect_fderiv {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {f : SpaceTime → E} {z : SpaceTime} (hz : z ∈ O)
    (hF : DifferentiableAt ℝ f z) (hParity : ∀ w ∈ O, f (soundSpaceReflect w) = L (f w)) :
    fderiv ℝ f (soundSpaceReflect z) = L.comp ((fderiv ℝ f z).comp soundSpaceReflect) := by
  have hF' : HasFDerivAt f (fderiv ℝ f z) (soundSpaceReflect (soundSpaceReflect z)) := by
    rw [soundSpaceReflect_involution]
    exact hF.hasFDerivAt
  have ha := L.hasFDerivAt.comp (soundSpaceReflect z)
    (hF'.comp (soundSpaceReflect z) soundSpaceReflect.hasFDerivAt)
  have hEq : f =ᶠ[𝓝 (soundSpaceReflect z)] fun w => L (f (soundSpaceReflect w)) := by
    filter_upwards [hO.mem_nhds (hR hz)] with w hw
    simpa only [soundSpaceReflect_involution] using hParity (soundSpaceReflect w) (hR hw)
  exact (ha.congr_of_eventuallyEq hEq).fderiv

private theorem soundReflect_material
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {f : SpaceTime → E} {v : SpaceTime → Space} {z : SpaceTime}
    (hV : v (soundSpaceReflect z) = -v z)
    (hF : fderiv ℝ f (soundSpaceReflect z) = L.comp ((fderiv ℝ f z).comp soundSpaceReflect)) :
    materialDerivative v f (soundSpaceReflect z) = L (materialDerivative v f z) := by
  unfold materialDerivative
  rw [hF,hV,comp_apply,comp_apply,soundSpaceReflect_apply,neg_neg]

private theorem soundReflect_scalarGradient {c : SpaceTime → ℝ} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hcR : DifferentiableAt ℝ c (soundSpaceReflect z))
    (hD : fderiv ℝ c (soundSpaceReflect z) =
      (ContinuousLinearMap.id ℝ ℝ).comp ((fderiv ℝ c z).comp soundSpaceReflect)) :
    spatialGradient c (soundSpaceReflect z) = -spatialGradient c z := by
  apply ext_inner_right ℝ
  intro e
  rw [inner_neg_left,spatialGradient_inner hcR,spatialGradient_inner hc]
  change fderiv ℝ c (soundSpaceReflect z) (0,e) = -fderiv ℝ c z (0,e)
  rw [hD,comp_apply,comp_apply,id_apply,soundSpaceReflect_apply]
  rw [show ((0:ℝ),-e) = -((0:ℝ),e) by simp,map_neg]

private theorem soundReflect_velocityJacobian {v : SpaceTime → Space} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (hvR : DifferentiableAt ℝ v (soundSpaceReflect z))
    (hD : fderiv ℝ v (soundSpaceReflect z) =
      (-ContinuousLinearMap.id ℝ Space).comp ((fderiv ℝ v z).comp soundSpaceReflect)) :
    velocityJacobian v (soundSpaceReflect z) = velocityJacobian v z := by
  ext1 e
  rw [velocityJacobian_apply hvR,velocityJacobian_apply hv,directional,directional,hD,
    comp_apply,comp_apply,neg_apply,id_apply,soundSpaceReflect_apply]
  rw [show ((0:ℝ),-e) = -((0:ℝ),e) by simp,map_neg,neg_neg]

private theorem soundReflect_divergence {v : SpaceTime → Space} {z : SpaceTime}
    (h : velocityJacobian v (soundSpaceReflect z) = velocityJacobian v z) :
    spatialDivergence v (soundSpaceReflect z) = spatialDivergence v z := by
  change (∑ i : Fin 3, velocityJacobian v (soundSpaceReflect z) (axis i) i) =
    ∑ i : Fin 3, velocityJacobian v z (axis i) i
  rw [h]

set_option maxHeartbeats 6500000 in
theorem soundResidual_reflection_of_differentiable {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {z : SpaceTime} (hz : z ∈ O)
    (hv : ∀ z ∈ O, DifferentiableAt ℝ v z) (hc : ∀ z ∈ O, DifferentiableAt ℝ c z)
    (hV : ∀ x ∈ O, v (soundSpaceReflect x) = -v x)
    (hC : ∀ x ∈ O, c (soundSpaceReflect x) = c x) :
    soundResidual v c (soundSpaceReflect z) = (-(soundResidual v c z).fst,(soundResidual v c z).snd) := by
  have hv₀ := hv z hz
  have hv₁ := hv (soundSpaceReflect z) (hR hz)
  have hc₀ := hc z hz
  have hc₁ := hc (soundSpaceReflect z) (hR hz)
  have hvD := soundReflect_fderiv hO hR (-ContinuousLinearMap.id ℝ Space) hz hv₀
    (fun w hw => by simpa only [neg_apply,id_apply] using hV w hw)
  have hcD := soundReflect_fderiv hO hR (ContinuousLinearMap.id ℝ ℝ) hz hc₀
    (fun w hw => hC w hw)
  apply Prod.ext <;>
    simp only [soundResidual,soundReflect_material (-ContinuousLinearMap.id ℝ Space) (hV z hz) hvD,
      soundReflect_material (ContinuousLinearMap.id ℝ ℝ) (hV z hz) hcD,neg_apply,id_apply,
      hC z hz,soundReflect_scalarGradient hc₀ hc₁ hcD,
      soundReflect_divergence (soundReflect_velocityJacobian hv₀ hv₁ hvD),
      smul_neg,Prod.fst,Prod.snd] <;> abel

theorem soundResidual_reflection {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {z : SpaceTime} (hz : z ∈ O)
    (hv : ContDiffOn ℝ ∞ v O) (hc : ContDiffOn ℝ ∞ c O)
    (hV : ∀ x ∈ O, v (soundSpaceReflect x) = -v x)
    (hC : ∀ x ∈ O, c (soundSpaceReflect x) = c x) :
    soundResidual v c (soundSpaceReflect z) = (-(soundResidual v c z).fst,(soundResidual v c z).snd) :=
  soundResidual_reflection_of_differentiable hO hR hz
    (fun z hz => (hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
    (fun z hz => (hc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) hV hC

/-- The Jacobian and mass coefficient of an odd velocity and even sound
speed are even on the original physical slab. -/
theorem soundBackgroundReflection_materialCoefficients {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ∀ z ∈ O, DifferentiableAt ℝ v z) (hc : ∀ z ∈ O, DifferentiableAt ℝ c z)
    (hV : ∀ z ∈ O, v (soundSpaceReflect z) = -v z)
    (hC : ∀ z ∈ O, c (soundSpaceReflect z) = c z)
    {z : SpaceTime} (hz : z ∈ O) :
    velocityJacobian v (soundSpaceReflect z) = velocityJacobian v z ∧
      materialDerivative v c (soundSpaceReflect z) = materialDerivative v c z ∧
      spatialDivergence v (soundSpaceReflect z)-materialDerivative v c (soundSpaceReflect z)/c (soundSpaceReflect z) =
        spatialDivergence v z-materialDerivative v c z/c z := by
  have hvD := soundReflect_fderiv hO hR (-ContinuousLinearMap.id ℝ Space) hz (hv z hz)
    (fun w hw => by simpa only [neg_apply,id_apply] using hV w hw)
  have hcD := soundReflect_fderiv hO hR (ContinuousLinearMap.id ℝ ℝ) hz (hc z hz) hC
  have hJ := soundReflect_velocityJacobian (hv z hz) (hv _ (hR hz)) hvD
  have hM := soundReflect_material (ContinuousLinearMap.id ℝ ℝ) (hV z hz) hcD
  change materialDerivative v c (soundSpaceReflect z) = materialDerivative v c z at hM
  exact ⟨hJ,hM,by rw [soundReflect_divergence hJ,hM,hC z hz]⟩

set_option maxHeartbeats 7900000 in
theorem soundLinearization_reflection {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) {v w : SpaceTime → Space} {c σ : SpaceTime → ℝ}
    {z : SpaceTime} (hz : z ∈ O)
    (hv : ContDiffOn ℝ ∞ v O) (hc : ContDiffOn ℝ ∞ c O)
    (hw : ContDiffOn ℝ ∞ w O) (hσ : ContDiffOn ℝ ∞ σ O)
    (hV : ∀ x ∈ O, v (soundSpaceReflect x) = -v x)
    (hC : ∀ x ∈ O, c (soundSpaceReflect x) = c x)
    (hW : ∀ x ∈ O, w (soundSpaceReflect x) = -w x)
    (hS : ∀ x ∈ O, σ (soundSpaceReflect x) = σ x) :
    soundLinearization v c w σ (soundSpaceReflect z) =
      (-(soundLinearization v c w σ z).fst,(soundLinearization v c w σ z).snd) := by
  have hv₀ := (hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hv₁ := (hv.contDiffAt (hO.mem_nhds (hR hz))).differentiableAt (by simp)
  have hc₀ := (hc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hc₁ := (hc.contDiffAt (hO.mem_nhds (hR hz))).differentiableAt (by simp)
  have hw₀ := (hw.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hw₁ := (hw.contDiffAt (hO.mem_nhds (hR hz))).differentiableAt (by simp)
  have hσ₀ := (hσ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hσ₁ := (hσ.contDiffAt (hO.mem_nhds (hR hz))).differentiableAt (by simp)
  have hvD := soundReflect_fderiv hO hR (-ContinuousLinearMap.id ℝ Space) hz hv₀
    (fun x hx => by simpa only [neg_apply,id_apply] using hV x hx)
  have hwD := soundReflect_fderiv hO hR (-ContinuousLinearMap.id ℝ Space) hz hw₀
    (fun x hx => by simpa only [neg_apply,id_apply] using hW x hx)
  have hcD := soundReflect_fderiv hO hR (ContinuousLinearMap.id ℝ ℝ) hz hc₀
    (fun x hx => hC x hx)
  have hσD := soundReflect_fderiv hO hR (ContinuousLinearMap.id ℝ ℝ) hz hσ₀
    (fun x hx => hS x hx)
  have hProdD := soundReflect_fderiv hO hR (ContinuousLinearMap.id ℝ ℝ)
    (f := fun y => c y*σ y) hz (hc₀.mul hσ₀)
    (fun x hx => by
      change c (soundSpaceReflect x)*σ (soundSpaceReflect x) = c x*σ x
      rw [hC x hx,hS x hx])
  have hProdGrad : spatialGradient (fun y => c y*σ y) (soundSpaceReflect z) =
      -spatialGradient (fun y => c y*σ y) z :=
    soundReflect_scalarGradient (c := fun y => c y*σ y) (hc₀.mul hσ₀) (hc₁.mul hσ₁) hProdD
  have hMixed : fderiv ℝ c (soundSpaceReflect z) (0,-w z) =
      fderiv ℝ c z (0,w z) := by
    rw [hcD,comp_apply,comp_apply,id_apply,soundSpaceReflect_apply,neg_neg]
  apply Prod.ext <;> simp only [soundLinearization,Prod.fst,Prod.snd,
    soundReflect_material (-ContinuousLinearMap.id ℝ Space) (hV z hz) hwD,
    soundReflect_material (ContinuousLinearMap.id ℝ ℝ) (hV z hz) hσD,
    soundReflect_velocityJacobian hv₀ hv₁ hvD,soundReflect_divergence
      (soundReflect_velocityJacobian hw₀ hw₁ hwD),soundReflect_divergence
      (soundReflect_velocityJacobian hv₀ hv₁ hvD),
    hProdGrad,hMixed,
    hC z hz,hS z hz,hW z hz,neg_apply,id_apply,map_neg] <;> abel

end ChaplyginBlowup.Acoustic
