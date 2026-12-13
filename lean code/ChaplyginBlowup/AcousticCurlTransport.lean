import ChaplyginBlowup.OrderedDerivatives
import ChaplyginBlowup.Equation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NoncommRing

/-! Spatial commutation in the acoustic covector equation. This identity
uses two spatial derivatives and leaves time regularity to the weak equation. -/

noncomputable section

open Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "∂ₛ" => (fun (i : Fin 3) (f : Space → ℝ) => directional (axis i) f)

private theorem differentiable_partial {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Differentiable ℝ (∂ₛ i f) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero

private theorem partial_comm {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    (i k : Fin 3) (x : Space) : ∂ₛ i (∂ₛ k f) x = ∂ₛ k (∂ₛ i f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  change (fderiv ℝ (fun y => fderiv ℝ f y (axis k)) x) (axis i) =
    (fderiv ℝ (fun y => fderiv ℝ f y (axis i)) x) (axis k)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  have hConst (a : Fin 3) : fderiv ℝ (fun _ : Space => axis a) x = 0 := by
    exact congrFun (fderiv_const (𝕜 := ℝ) (E := Space) (axis a)) x
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    hConst,zero_apply,map_zero,zero_add]
  exact (hf.contDiffAt.isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])).eq (axis i) (axis k)

def acousticCurlComponent (q : Space → Space) (i k : Fin 3) (x : Space) : ℝ :=
  ∂ₛ i (fun y => q y k) x - ∂ₛ k (fun y => q y i) x

/-- The kth component of (v · ∇)q + (∇v)ᵀq. -/
def acousticCovectorTransportComponent (v q : Space → Space) (k : Fin 3) (x : Space) : ℝ :=
  ∑ l : Fin 3, (v x l * ∂ₛ l (fun y => q y k) x +
    ∂ₛ k (fun y => v y l) x * q x l)

theorem acousticCurl_covectorTransport_eq (v q : Space → Space)
    (hv : ContDiff ℝ 2 v) (hq : ContDiff ℝ 2 q)
    (i k : Fin 3) (x : Space) :
    ∂ₛ i (acousticCovectorTransportComponent v q k) x -
      ∂ₛ k (acousticCovectorTransportComponent v q i) x =
    ∑ l : Fin 3, (v x l * ∂ₛ l (acousticCurlComponent q i k) x +
      ∂ₛ i (fun y => v y l) x * acousticCurlComponent q l k x +
      ∂ₛ k (fun y => v y l) x * acousticCurlComponent q i l x) := by
  let V (l : Fin 3) (y : Space) := v y l
  let Q (l : Fin 3) (y : Space) := q y l
  have hV (l : Fin 3) : ContDiff ℝ 2 (V l) :=
    (EuclideanSpace.proj l : Space →L[ℝ] ℝ).contDiff.comp hv
  have hQ (l : Fin 3) : ContDiff ℝ 2 (Q l) :=
    (EuclideanSpace.proj l : Space →L[ℝ] ℝ).contDiff.comp hq
  have hMul (a : Fin 3) {f g : Space → ℝ}
      (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
      ∂ₛ a (fun y => f y * g y) x = ∂ₛ a f x*g x+f x*∂ₛ a g x := by
    have h := (hf x).hasFDerivAt.mul (hg x).hasFDerivAt
    change fderiv ℝ (f * g) x (axis a) =
      fderiv ℝ f x (axis a)*g x+f x*fderiv ℝ g x (axis a)
    rw [h.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  let flux (b l : Fin 3) (y : Space) := V l y*∂ₛ l (Q b) y+∂ₛ b (V l) y*Q l y
  have hFlux (a b : Fin 3) :
      ∂ₛ a (acousticCovectorTransportComponent v q b) x = ∑ l : Fin 3,
        ((∂ₛ a (V l) x*∂ₛ l (Q b) x+V l x*∂ₛ a (∂ₛ l (Q b)) x)+
          (∂ₛ a (∂ₛ b (V l)) x*Q l x+∂ₛ b (V l) x*∂ₛ a (Q l) x)) := by
    have hF (l : Fin 3) : Differentiable ℝ (fun y => V l y*∂ₛ l (Q b) y) :=
      ((hV l).differentiable two_ne_zero).mul (differentiable_partial (hQ b) l)
    have hG (l : Fin 3) : Differentiable ℝ (fun y => ∂ₛ b (V l) y*Q l y) :=
      (differentiable_partial (hV l) b).mul ((hQ l).differentiable two_ne_zero)
    change fderiv ℝ (fun y => ∑ l : Fin 3, flux b l y) x (axis a) = _
    have hFluxDiff (l : Fin 3) (_ : l ∈ Finset.univ) : DifferentiableAt ℝ (flux b l) x :=
      ((hF l).add (hG l)) x
    rw [fderiv_fun_sum hFluxDiff, ContinuousLinearMap.sum_apply]
    apply sum_congr rfl
    intro l _
    change fderiv ℝ (flux b l) x (axis a) = _
    rw [show flux b l = (fun y => V l y*∂ₛ l (Q b) y)+
        (fun y => ∂ₛ b (V l) y*Q l y) from rfl,
      fderiv_add (hF l x) (hG l x),add_apply]
    exact congrArg₂ (· + ·)
      (hMul a ((hV l).differentiable two_ne_zero) (differentiable_partial (hQ b) l))
      (hMul a (differentiable_partial (hV l) b) ((hQ l).differentiable two_ne_zero))
  have hDC (l : Fin 3) : ∂ₛ l (acousticCurlComponent q i k) x =
      ∂ₛ l (∂ₛ i (Q k)) x-∂ₛ l (∂ₛ k (Q i)) x := by
    change fderiv ℝ (∂ₛ i (Q k)-∂ₛ k (Q i)) x (axis l) = _
    rw [fderiv_sub (differentiable_partial (hQ k) i x) (differentiable_partial (hQ i) k x),sub_apply] <;> rfl
  rw [hFlux i k,hFlux k i,← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rw [hDC l,partial_comm (hV l) i k x,partial_comm (hQ k) i l x,partial_comm (hQ i) k l x]
  simp only [acousticCurlComponent,V,Q]
  ring

/-- The curl two-form, pulled back by the same flow Jacobian, has zero
time derivative whenever the matrix transport and variational equations
hold at the time in question. -/
theorem hasDerivWithinAt_acousticCurl_pullback_zero
    {I : Set ℝ} {t : ℝ} {F C : ℝ → (Space →L[ℝ] Space)} (M : Space →L[ℝ] Space)
    (hF : HasDerivWithinAt F (M*F t) I t)
    (hC : HasDerivWithinAt C (-(M.adjoint*C t+C t*M)) I t) :
    HasDerivWithinAt (fun s => (F s).adjoint*C s*F s) 0 I t := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have hMul : adj (M*F t) = (F t).adjoint*M.adjoint := by
    change star (M*F t) = star (F t)*star M
    exact star_mul M (F t)
  have hAdj : HasDerivWithinAt (fun s => (F s).adjoint) ((F t).adjoint*M.adjoint) I t := by
    have h := adj.hasFDerivAt.comp_hasDerivWithinAt t hF
    change HasDerivWithinAt (fun s => (F s).adjoint) (adj (M*F t)) I t at h
    rwa [hMul] at h
  have h := (hAdj.mul hC).mul hF
  have hZero : (((F t).adjoint*M.adjoint)*C t+
      (F t).adjoint*(-(M.adjoint*C t+C t*M)))*F t+
      ((F t).adjoint*C t)*(M*F t) = 0 := by
    noncomm_ring
  change HasDerivWithinAt (fun s => (F s).adjoint*C s*F s)
    (((F t).adjoint*M.adjoint*C t+(F t).adjoint*(-(M.adjoint*C t+C t*M)))*F t+
      ((F t).adjoint*C t)*(M*F t)) I t at h
  rwa [hZero] at h

end ChaplyginBlowup.Acoustic
