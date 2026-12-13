import ChaplyginBlowup.SeedGevreyParameterPolynomial
import ChaplyginBlowup.SoundMeanMomentumReadout
import ChaplyginBlowup.SeedGevreySpatialLinear

/-! The mean scalar is estimated through the momentum equation.
The transport products in the gradient of cσ have two Mach factors. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Seed

private def transportComponent (i : Fin 3) : Space →L[ℝ] Space →L[ℝ] Space :=
  ((smulRightL ℝ ℝ Space (ContinuousLinearMap.id ℝ ℝ)).flip).comp (EuclideanSpace.proj i)

private theorem transportComponent_apply (i : Fin 3) (v w : Space) :
    transportComponent i v w = v i • w := rfl

set_option maxHeartbeats 9000000 in
theorem exists_seedMean_soundProductGradient_gevrey_polynomial :
    ∃ P : ℝ, ∃ k : ℕ, 0 < P ∧ ∀ {x A B D F R : ℝ}, 1 ≤ x →
    0 ≤ A → 0 ≤ B → 0 ≤ D → 0 ≤ F → 0 ≤ R →
    A ≤ x → B ≤ x → D ≤ x → F ≤ x → R ≤ x →
    ∃ C : ℝ, 0 < C ∧ C ≤ P*x^k ∧ ∀ {μ : ℝ}, 0 ≤ μ →
      ∀ (Z U Dt G : Space → AcousticFibre),
      ContDiff ℝ ∞ Z → ContDiff ℝ ∞ U → ContDiff ℝ ∞ Dt → ContDiff ℝ ∞ G →
      SpatialGevreyL2 Z (A*μ) R → SpatialGevreyL2 U (B*μ) R →
      SpatialGevreyL2 Dt (D*μ^2) R → SpatialGevreyL2 G (F*μ^2) R →
      let W (x : Space) := soundRest+Z x
      (∀ x, Dt x = (∑ i, soundPrincipal (axis i) (W x) (fderiv ℝ U x (axis i)))+
        linearSoundLowerFromSpatialDerivative (fderiv ℝ W x) (U x)+G x) →
      SpatialGevreyL2 (gradient (fun x => (W x).fst*(U x).fst)) (C*μ^2) (8*R) := by
  let S := WithLp.sndL 2 ℝ ℝ Space
  obtain ⟨K,hK,hSup⟩ := exists_SpatialGevreySup_of_L2 (F := Space)
  let M := ∑ i : Fin 3, ‖transportComponent i‖
  let s : Polynomial ℝ := Polynomial.C ‖S‖
  let u : Polynomial ℝ := Polynomial.X
  let a : Polynomial ℝ := Polynomial.C K*(1+8*u+(4*u)^2*4)
  let b := Polynomial.C M*(a*s*u*(4*u*(s*u)))
  let p := 1+(s*u+b+b+s*u)
  obtain ⟨P,hP,hPoly⟩ := exists_seedPolynomial_powerBound p
  refine ⟨P,p.natDegree,hP,?_⟩
  intro x A B D F R hx hA hB hD hF hR hAx hBx hDx hFx hRx
  let L := K*(1+8*R+(4*R)^2*4)
  let C₀ := M*(L*‖S‖*A*(4*R*(‖S‖*B)))
  let C₁ := M*(L*‖S‖*B*(4*R*(‖S‖*A)))
  let C := 1+(‖S‖*D+C₀+C₁+‖S‖*F)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hM : 0 ≤ M := sum_nonneg fun i _ => norm_nonneg (transportComponent i)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hCost : C ≤ p.eval x := by
    simp [p,b,a,s,u,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow]
    dsimp only [C,C₀,C₁,L]
    gcongr
  refine ⟨C,by dsimp only [C]; positivity,hCost.trans (hPoly x hx),?_⟩
  intro μ hμ Z U Dt G hZ hU hDt hG hZL hUL hDtL hGL W hEq
  let v := S ∘ Z
  let u := S ∘ U
  let d := S ∘ Dt
  let f := S ∘ G
  have hv : ContDiff ℝ ∞ v := S.contDiff.comp hZ
  have hu : ContDiff ℝ ∞ u := S.contDiff.comp hU
  have hd : ContDiff ℝ ∞ d := S.contDiff.comp hDt
  have hf : ContDiff ℝ ∞ f := S.contDiff.comp hG
  have hvm : 0 ≤ (‖S‖*A)*μ := by positivity
  have hum : 0 ≤ (‖S‖*B)*μ := by positivity
  have hvL : SpatialGevreyL2 v ((‖S‖*A)*μ) R := by
    simpa only [mul_assoc] using hZL.postcomp hZ S
  have huL : SpatialGevreyL2 u ((‖S‖*B)*μ) R := by
    simpa only [mul_assoc] using hUL.postcomp hU S
  have hvS : SpatialGevreySup v ((L*‖S‖*A)*μ) (4*R) := by
    simpa only [L,mul_assoc] using hSup hvm hR hv hvL
  have huS : SpatialGevreySup u ((L*‖S‖*B)*μ) (4*R) := by
    simpa only [L,mul_assoc] using hSup hum hR hu huL
  have h₄ : 0 ≤ 4*R := by positivity
  have h₈ : R ≤ 8*R := by linarith
  have hR' : 2*(4*R) = 8*R := by ring
  have hV (i : Fin 3) : ContDiff ℝ ∞ (directional (axis i) v) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ hv.contDiffOn)
  have hU' (i : Fin 3) : ContDiff ℝ ∞ (directional (axis i) u) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ hu.contDiffOn)
  let P (i : Fin 3) (x : Space) := transportComponent i (v x) (directional (axis i) u x)
  let Q (i : Fin 3) (x : Space) := transportComponent i (u x) (directional (axis i) v x)
  have hP₀ (i : Fin 3) : ContDiff ℝ ∞ (P i) :=
    (((transportComponent i).contDiff.comp hv).clm_apply (hU' i))
  have hQ₀ (i : Fin 3) : ContDiff ℝ ∞ (Q i) :=
    (((transportComponent i).contDiff.comp hu).clm_apply (hV i))
  have hP (i : Fin 3) : SpatialGevreyL2 (P i)
      ((‖transportComponent i‖*(L*‖S‖*A*(4*R*(‖S‖*B))))*μ^2) (8*R) := by
    have h := SpatialGevreyL2.bilinear (transportComponent i) hv (hU' i)
      (by positivity) (by positivity) h₄ hvS (huL.directional hu hum hR i)
    rw [hR'] at h
    convert h using 1 <;> ring
  have hQ (i : Fin 3) : SpatialGevreyL2 (Q i)
      ((‖transportComponent i‖*(L*‖S‖*B*(4*R*(‖S‖*A))))*μ^2) (8*R) := by
    have h := SpatialGevreyL2.bilinear (transportComponent i) hu (hV i)
      (by positivity) (by positivity) h₄ huS (hvL.directional hv hvm hR i)
    rw [hR'] at h
    convert h using 1 <;> ring
  let P₀ (x : Space) := ∑ i, P i x
  let Q₀ (x : Space) := ∑ i, Q i x
  have hP₀s : ContDiff ℝ ∞ P₀ := ContDiff.sum fun i _ => hP₀ i
  have hQ₀s : ContDiff ℝ ∞ Q₀ := ContDiff.sum fun i _ => hQ₀ i
  have hP₀G : SpatialGevreyL2 P₀ (C₀*μ^2) (8*R) := by
    convert SpatialGevreyL2.finset_sum univ (fun i _ => hP₀ i) (fun i _ => hP i) using 1
    simp only [C₀,M,Finset.sum_mul]
  have hQ₀G : SpatialGevreyL2 Q₀ (C₁*μ^2) (8*R) := by
    convert SpatialGevreyL2.finset_sum univ (fun i _ => hQ₀ i) (fun i _ => hQ i) using 1
    simp only [C₁,M,Finset.sum_mul]
  have hdG : SpatialGevreyL2 d ((‖S‖*D)*μ^2) (8*R) :=
    spatialGevreyL2_mono (by positivity) hR le_rfl h₈
      (by simpa only [mul_assoc] using hDtL.postcomp hDt S)
  have hfG : SpatialGevreyL2 f ((‖S‖*F)*μ^2) (8*R) :=
    spatialGevreyL2_mono (by positivity) hR le_rfl h₈
      (by simpa only [mul_assoc] using hGL.postcomp hG S)
  have hId : gradient (fun x => (W x).fst*(U x).fst) = fun x => d x+P₀ x+Q₀ x+(-f x) := by
    funext x
    have hW : HasFDerivAt (W : Space → AcousticFibre) (fderiv ℝ Z x) x :=
      ((hZ.differentiable (by simp)) x).hasFDerivAt.const_add soundRest
    have h := gradient_meanSoundProduct_eq hW.differentiableAt ((hU.differentiable (by simp)) x) (hEq x)
    rw [hW.fderiv] at h
    rw [h,sub_eq_add_neg]
    change _ = (Dt x).snd+P₀ x+Q₀ x+(-((G x).snd))
    have hcoef (y : Space) : (W y).snd = v y := by
      change (0:Space)+(Z y).snd = (Z y).snd
      exact zero_add _
    simp only [P₀,Q₀,P,Q,transportComponent_apply,hcoef,directional,
      show fderiv ℝ u x = S.comp (fderiv ℝ U x) from
        (S.hasFDerivAt.comp x ((hU.differentiable (by simp)) x).hasFDerivAt).fderiv,
      show fderiv ℝ v x = S.comp (fderiv ℝ Z x) from
        (S.hasFDerivAt.comp x ((hZ.differentiable (by simp)) x).hasFDerivAt).fderiv,
      comp_apply, S, WithLp.sndL_apply, v, u, Function.comp_apply]
  have hBound := (((hdG.add hd hP₀s hP₀G).add (hd.add hP₀s) hQ₀s hQ₀G).add
    ((hd.add hP₀s).add hQ₀s) hf.neg (hfG.neg hf))
  rw [hId]
  exact spatialGevreyL2_mono (by positivity) (by positivity)
    (by dsimp only [C]; nlinarith only [sq_nonneg μ]) le_rfl hBound

theorem exists_seedMean_soundProductGradient_gevrey {A B D F R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 ≤ μ →
      ∀ (Z U Dt G : Space → AcousticFibre),
      ContDiff ℝ ∞ Z → ContDiff ℝ ∞ U → ContDiff ℝ ∞ Dt → ContDiff ℝ ∞ G →
      SpatialGevreyL2 Z (A*μ) R → SpatialGevreyL2 U (B*μ) R →
      SpatialGevreyL2 Dt (D*μ^2) R → SpatialGevreyL2 G (F*μ^2) R →
      let W (x : Space) := soundRest+Z x
      (∀ x, Dt x = (∑ i, soundPrincipal (axis i) (W x) (fderiv ℝ U x (axis i)))+
        linearSoundLowerFromSpatialDerivative (fderiv ℝ W x) (U x)+G x) →
      SpatialGevreyL2 (gradient (fun x => (W x).fst*(U x).fst)) (C*μ^2) (8*R) := by
  obtain ⟨_,_,_,h⟩ := exists_seedMean_soundProductGradient_gevrey_polynomial
  obtain ⟨C,hC,_,hResult⟩ := h (x := 1+A+B+D+F+R) (by linarith) hA hB hD hF hR
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨C,hC,hResult⟩

end ChaplyginBlowup.Acoustic
