import ChaplyginBlowup.SeedGevreyParameterPolynomial
import ChaplyginBlowup.SeedMeanSoundSup
import ChaplyginBlowup.SeedGevreyPositivePower
import ChaplyginBlowup.AcousticLocalization

/-! Recover the mean sound-speed gradient from the gradient of cσ.
The scalar itself is quadratic in the spatial supremum norm, with
its zero-order L² norm remaining linear in the Mach number. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Newtonian

set_option maxHeartbeats 11500000 in
theorem exists_seedMean_scalarGevrey_of_productGradient_polynomial :
    ∃ Bₚ : ℝ, ∃ k : ℕ, 0 < Bₚ ∧ ∀ {x A B C R : ℝ}, 1 ≤ x →
    0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ R → A ≤ x → B ≤ x → C ≤ x → R ≤ x →
    ∃ M S : ℝ, 0 < M ∧ 1 ≤ S ∧ M ≤ Bₚ*x^k ∧ S ≤ Bₚ*x^k ∧ ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ 1 →
      ∀ {c σ : Space → ℝ}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ σ →
      (∀ x, c x ∈ Icc ((2:ℝ)⁻¹) 2) → HasCompactSupport σ →
      SpatialGevreySup c A R →
      SpatialGevreyL2 σ (B*μ) R →
      SpatialGevreyL2 (gradient c) (C*μ^2) R →
      SpatialGevreyL2 (gradient (fun x => c x*σ x)) (C*μ^2) R →
      SpatialGevreyL2 (gradient σ) (M*μ^2) S ∧ SpatialGevreySup σ (M*μ^2) S := by
  let P : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  obtain ⟨K,hK,hSupReal⟩ := exists_SpatialGevreySup_of_L2 (F := ℝ)
  obtain ⟨L,hL,hSupVec⟩ := exists_SpatialGevreySup_of_L2 (F := Space)
  let X : Polynomial ℝ := Polynomial.X
  let m : Polynomial ℝ := Polynomial.C ‖P‖
  let v := 8*X+((3*X)*(X*(3*2)+2))
  let a := Polynomial.C K*(1+8*X+(4*X)^2*4)*X
  let d := m*8*(X+m*a*X)
  let e := Polynomial.C L*(1+8*(2*v)+(8*v)^2*4)*d
  let ag := 12*Real.sqrt Sobolev.agmonSphereCost
  let J := (1+d+e+Polynomial.C ag*(X*(1+X)))+(1+8*v)
  obtain ⟨Bₚ,hBₚ,hPoly⟩ := exists_seedPolynomial_powerBound J
  refine ⟨Bₚ,J.natDegree,hBₚ,?_⟩
  intro x A B C R hx hA hB hC hR hAx hBx hCx hRx
  have hx₀ := zero_le_one.trans hx
  let Aσ := K*(1+8*R+(4*R)^2*4)*B
  let R₁ := max (8*R) ((3*R)*(A*(3*2)+2))
  let C₁ := C+‖P‖*Aσ*C
  let C₂ := ‖P‖*8*C₁
  let C₃ := L*(1+8*(2*R₁)+(8*R₁)^2*4)*C₂
  let C₀ := 12*Real.sqrt Sobolev.agmonSphereCost*(C*(1+R))
  let M := 1+C₂+C₃+C₀
  let S := max 1 (8*R₁)
  have hR₁ : 0 ≤ R₁ := (show 0 ≤ 8*R by positivity).trans (le_max_left _ _)
  have hAσ : 0 ≤ Aσ := by dsimp only [Aσ]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hPos : 0 < M := by dsimp only [M]; linarith
  have hV₀ : 0 ≤ v.eval x := by simp [v,X]; positivity
  have hv : R₁ ≤ v.eval x := by
    dsimp only [R₁]
    simp [v,X]
    constructor
    · exact (mul_le_mul_of_nonneg_left hRx (by norm_num : (0:ℝ) ≤ 8)).trans
        (le_add_of_nonneg_right (by positivity))
    · apply le_trans _ (le_add_of_nonneg_left (by positivity))
      gcongr
  have ha : Aσ ≤ a.eval x := by
    simp [a,X]
    dsimp only [Aσ]
    gcongr
  have ha₀ := hAσ.trans ha
  have hd : C₂ ≤ d.eval x := by
    simp only [d,Polynomial.eval_mul,Polynomial.eval_add,m,Polynomial.eval_C,
      Polynomial.eval_ofNat,X,Polynomial.eval_X]
    dsimp only [C₂,C₁]
    gcongr
  have hD₀ : 0 ≤ d.eval x := hC₂.trans hd
  have he : C₃ ≤ e.eval x := by
    simp only [e,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_ofNat,Polynomial.eval_C,Polynomial.eval_one]
    dsimp only [C₃]
    gcongr
  have hg : C₀ ≤ ag*(x*(1+x)) := by dsimp only [C₀,ag]; gcongr
  have he₀ := hC₃.trans he
  have hag : 0 ≤ ag*(x*(1+x)) := by dsimp only [ag]; positivity
  have hJ : J.eval x = (1+d.eval x+e.eval x+ag*(x*(1+x)))+(1+8*v.eval x) := by
    simp [J,X]
  have hMP : M ≤ J.eval x := by rw [hJ]; dsimp only [M]; linarith only [hd,he,hg,hV₀]
  have hSP : S ≤ J.eval x := by
    rw [hJ]; apply max_le <;> linarith only [hv,hV₀,hD₀,he₀,hag]
  refine ⟨M,S,hPos,le_max_left _ _,hMP.trans (hPoly x hx),hSP.trans (hPoly x hx),?_⟩
  intro μ hμ hμ₁ c σ hc hσ hRange hSupp hcG hσG hcD hProd
  have hσSup : SpatialGevreySup σ (Aσ*μ) (4*R) := by
    simpa only [Aσ,mul_assoc] using hSupReal (mul_nonneg hB hμ) hR hσ hσG
  have hCinv : SpatialGevreySup (fun x => (c x)⁻¹) 8 ((3*R)*(A*(3*2)+2)) := by
    have h := spatialGevreySup_positivePower hc (P := 2) (p := -1)
      (by norm_num) hA hR (by norm_num) hRange hcG
    simpa only [Real.rpow_neg_one,show (2:ℝ)^3 = 8 by norm_num] using h
  have hRplus : 0 ≤ (3*R)*(A*(3*2)+2) := by positivity
  have hInv : SpatialGevreySup (fun x => (c x)⁻¹) 8 R₁ := by
    intro l x
    exact (hCinv l x).trans (by gcongr; exact le_max_right _ _)
  have hcPos (x : Space) : 0 < c x := (by norm_num : (0:ℝ) < 2⁻¹).trans_le (hRange x).1
  have hDiffInv : ContDiff ℝ ∞ (fun x => (c x)⁻¹) := hc.inv (fun x => (hcPos x).ne')
  let G := gradient (fun x => c x*σ x)
  let H (x : Space) := σ x • gradient c x
  have hG : ContDiff ℝ ∞ G := smooth_gradient (hc.mul hσ)
  have hH : ContDiff ℝ ∞ H := hσ.smul (smooth_gradient hc)
  have h₄ : 0 ≤ 4*R := by positivity
  have h₈ : 4*R ≤ R₁ := (by linarith only [hR] : 4*R ≤ 8*R).trans (le_max_left _ _)
  have hRR : R ≤ R₁ := (by linarith only [hR] : R ≤ 4*R).trans h₈
  have hGradC := spatialGevreyL2_mono (mul_nonneg hC (sq_nonneg μ)) hR le_rfl
    (show R ≤ 4*R by linarith only [hR]) hcD
  have hHG : SpatialGevreyL2 H ((‖P‖*Aσ*C)*μ^2) R₁ := by
    have h := SpatialGevreyL2.bilinear P hσ (smooth_gradient hc)
      (mul_nonneg hAσ hμ) (mul_nonneg hC (sq_nonneg μ)) h₄ hσSup hGradC
    have he : 2*(4*R) = 8*R := by ring
    rw [he] at h
    change SpatialGevreyL2 H _ (8*R) at h
    refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ (le_max_left _ _) h
    calc
      _ = ((‖P‖*Aσ*C)*μ^2)*μ := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hμ₁
  have hProd' := spatialGevreyL2_mono (mul_nonneg hC (sq_nonneg μ)) hR le_rfl hRR hProd
  have hDelta : SpatialGevreyL2 (fun x => G x-H x) (C₁*μ^2) R₁ := by
    have h := hProd'.add hG hH.neg (hHG.neg hH)
    convert h using 1 with x
    · exact sub_eq_add_neg _ _
    · dsimp only [C₁]
      ring
  have hGr : gradient σ = fun x => (c x)⁻¹ • (G x-H x) := by
    funext x
    change _ = (c x)⁻¹ • (gradient (fun y => c y*σ y) x-σ x • gradient c x)
    rw [gradient_product ((hc.differentiable (by simp)) x) ((hσ.differentiable (by simp)) x),
      add_sub_cancel_right,smul_smul,inv_mul_cancel₀ (hcPos x).ne',one_smul]
  have hL2 : SpatialGevreyL2 (gradient σ) (C₂*μ^2) (2*R₁) := by
    rw [hGr]
    have h := SpatialGevreyL2.bilinear P hDiffInv (hG.sub hH) (by norm_num)
      (mul_nonneg hC₁ (sq_nonneg μ)) hR₁ hInv hDelta
    rw [show ‖P‖*8*(C₁*μ^2) = C₂*μ^2 by dsimp only [C₂]; ring] at h
    exact h
  have hLInf : SpatialGevreySup (gradient σ) (C₃*μ^2) (8*R₁) := by
    have h := hSupVec (mul_nonneg hC₂ (sq_nonneg μ)) (by positivity) (smooth_gradient hσ) hL2
    rw [show 4*(2*R₁) = 8*R₁ by ring] at h
    simpa only [C₃,mul_assoc] using h
  refine ⟨spatialGevreyL2_mono (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg μ))
    ((show 2*R₁ ≤ 8*R₁ by linarith).trans (le_max_right _ _)) hL2,?_⟩
  intro w x
  cases w with
  | nil =>
    have h := seedMean_scalar_sup_le hc hσ hSupp (fun y => by simpa only [one_div] using (hRange y).1)
      hC hR hProd x
    simpa only [List.map_nil,List.length_nil,pow_zero,Nat.factorial_zero,Nat.cast_one,
      one_pow,mul_one,orderedDerivative] using
      h.trans (mul_le_mul_of_nonneg_right (by dsimp only [M,C₀]; linarith) (sq_nonneg μ))
  | cons i w =>
    let Q : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have hb : directional (axis i) σ = Q ∘ gradient σ := by
      funext y
      change fderiv ℝ σ y (axis i) = _
      rw [← inner_gradient_left,inner_axis] <;> rfl
    rw [List.map_cons,orderedDerivative,← orderedDerivative_directional isOpen_univ _ _ hσ.contDiffOn (mem_univ x),
      hb,orderedDerivative_map isOpen_univ _ Q (smooth_gradient hσ).contDiffOn (mem_univ x)]
    have hQ : ‖Q‖ ≤ 1 := by
      apply opNorm_le_bound _ zero_le_one
      intro y
      change ‖y i‖ ≤ 1*‖y‖
      rw [one_mul]
      exact PiLp.norm_apply_le y i
    have ht (y : Space) : ‖Q y‖ ≤ ‖y‖ :=
      (Q.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hQ)
    have hRpow : (8*R₁)^w.length ≤ S^(i::w).length := by
      have hSR : 8*R₁ ≤ S := le_max_right 1 (8*R₁)
      have hS₁ : 1 ≤ S := le_max_left 1 (8*R₁)
      exact (pow_le_pow_left₀ (by positivity) hSR w.length).trans
        (pow_le_pow_right₀ hS₁ (by simp))
    have hFact : (w.length.factorial:ℝ)^2 ≤ ((i::w).length.factorial:ℝ)^2 := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast Nat.factorial_le (show w.length ≤ (i::w).length by simp)
    exact ((ht _).trans (hLInf w x)).trans (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg μ))
        hRpow (by positivity) (by positivity)) hFact (sq_nonneg _) (by positivity))

theorem exists_seedMean_scalarGevrey_of_productGradient {A B C R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ M S : ℝ, 0 < M ∧ 1 ≤ S ∧ ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ 1 →
      ∀ {c σ : Space → ℝ}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ σ →
      (∀ x, c x ∈ Icc ((2:ℝ)⁻¹) 2) → HasCompactSupport σ →
      SpatialGevreySup c A R →
      SpatialGevreyL2 σ (B*μ) R →
      SpatialGevreyL2 (gradient c) (C*μ^2) R →
      SpatialGevreyL2 (gradient (fun x => c x*σ x)) (C*μ^2) R →
      SpatialGevreyL2 (gradient σ) (M*μ^2) S ∧ SpatialGevreySup σ (M*μ^2) S := by
  obtain ⟨_,_,_,h⟩ := exists_seedMean_scalarGevrey_of_productGradient_polynomial
  obtain ⟨M,S,hM,hS,_,_,hResult⟩ := h (x := 1+A+B+C+R) (by linarith) hA hB hC hR
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨M,S,hM,hS,hResult⟩

end ChaplyginBlowup.Seed
