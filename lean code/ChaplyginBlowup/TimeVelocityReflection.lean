import ChaplyginBlowup.TimeWeakVelocityEquation
import ChaplyginBlowup.TimeGramProjection

/-! The two-source velocity equation as an equality in the whole Bochner space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {T : ℝ}

set_option maxHeartbeats 1800000 in
theorem exists_gramVelocity_reflectedGraph (hT : 0 < T)
    (U : ℝ → E →L[ℝ] F) (D : ℝ → F →L[ℝ] F)
    (hU : ContinuousOn U (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt U ((D t).comp (U t)) t)
    (hG : ∀ t ∈ Icc 0 T, IsUnit (gramOperator (U t))) (M : TimeL2 T E →L[ℝ] TimeL2 T F)
    (hM : ∀ q : TimeL2 T E, (M q : ℝ → F) =ᵐ[timeMeasure T] fun t => U t (q t))
    (J Γ B : TimeL2 T F →L[ℝ] TimeL2 T F)
    (hΓ : Γ.adjoint = Γ)
    (hJΓ : ∀ v : TimeL2 T F, ((J - Γ) v : ℝ → F) =ᵐ[timeMeasure T] fun t => D t (v t))
    (q : TimeL2 T E) (G₀ G₁ : TimeL2 T F)
    (hEq : let u := M q
      let f := G₀ - J.adjoint G₁ - (J - J.adjoint - B) u
      ∀ w : Graph T E, w ∈ H10 (E := E) T →
        ⟪u - G₁, M w.snd⟫ + ⟪f, M w.fst⟫ = 0) :
    ∃ P : TimeL2 T F →L[ℝ] TimeL2 T F, ∃ r : H1 (E := F) T,
      ‖P‖ ≤ 1 ∧ (∀ v : TimeL2 T F, ‖v - (2 : ℝ) • P v‖ = ‖v‖) ∧
      (∀ v : TimeL2 T F, (P v : ℝ → F) =ᵐ[timeMeasure T] fun t => gramProjection (U t) (v t)) ∧
      let z := (r : Graph T F).fst
      let s := P G₁
      let g := G₁ - s
      z = M q - s ∧
      (r : Graph T F).snd = P (G₀ - J.adjoint g - (J - B) s) +
        ((J - Γ) z - (2 : ℝ) • P ((J - Γ) z)) + P (B z) := by
  let u := M q
  let f := G₀ - J.adjoint G₁ - (J - J.adjoint - B) u
  let L := J - Γ
  obtain ⟨P, hPnorm, hPReflection, hP⟩ := exists_timeGramProjection U hU hG
  obtain ⟨r, hr⟩ := exists_gramVelocity_of_weak hT U D hU hD hd hG M hM q G₁ f hEq
  let z := (r : Graph T F).fst
  let z' := (r : Graph T F).snd
  let s := P G₁
  let F₀ := f - L.adjoint z - L z
  have hv : z = u - s := by
    apply Lp.ext
    filter_upwards [hr, hP G₁, Lp.coeFn_sub u s] with t ht hp hs
    change (u - s) t = u t - s t at hs
    change z t = (u - s) t
    rw [hs, hp]
    exact ht.1
  have hLadj := timeOperator_action_adjoint_ae D hD L hJΓ z
  have hF : (F₀ : ℝ → F) =ᵐ[timeMeasure T] fun t => f t - (D t).adjoint (z t) - D t (z t) := by
    filter_upwards [Lp.coeFn_sub (f - L.adjoint z) (L z), Lp.coeFn_sub f (L.adjoint z),
      hLadj, hJΓ z] with t h₁ h₂ h₃ h₄
    change F₀ t = (f - L.adjoint z) t - L z t at h₁
    change (f - L.adjoint z) t = f t - L.adjoint z t at h₂
    rw [h₁,h₂,h₃,h₄]
  have hDer : z' = L z + P F₀ := by
    apply Lp.ext
    filter_upwards [hr, hJΓ z, hP F₀, hF, Lp.coeFn_add (L z) (P F₀)] with t ht hL hP₀ hF₀ hSum
    change (L z + P F₀) t = L z t + P F₀ t at hSum
    change z' t = (L z + P F₀) t
    rw [hSum, hL, hP₀, hF₀, ht.1]
    exact ht.2
  refine ⟨P,r,hPnorm,hPReflection,hP,hv,?_⟩
  let g := G₁ - s
  change z' = P (G₀ - J.adjoint g - (J - B) s) + (L z - (2 : ℝ) • P (L z)) + P (B z)
  have hL' : L.adjoint = J.adjoint - Γ := by rw [show L = J - Γ from rfl, map_sub, hΓ]
  have hu : u = z + s := by rw [hv, sub_add_cancel]
  rw [hDer]
  dsimp only [F₀, f, g]
  rw [hL', hu]
  simp only [L, sub_apply, map_add, map_sub, two_smul]
  abel


omit [CompleteSpace F] in
/-- For an ordinary source, the pressure gradient is the complementary
projection of the true normalised Eulerian forcing. -/
theorem ordinaryMomentum_of_reflectedGraph
    (P A Γ B : TimeL2 T F →L[ℝ] TimeL2 T F) (u d G : TimeL2 T F)
    (hd : d = P G + ((A - Γ) u - (2 : ℝ) • P ((A - Γ) u)) + P (B u)) :
    let H := G - (A + A - (Γ + Γ + B)) u
    d + (A - Γ - B) u + (H - P H) = G := by
  intro H
  rw [hd]
  dsimp only [H]
  simp only [sub_apply, add_apply, map_add, map_sub, two_smul]
  abel

omit [CompleteSpace F] in
/-- The reflection preserves the full norm in the ordinary-source derivative estimate. -/
theorem ordinaryVelocityDerivative_norm_le (P D B : TimeL2 T F →L[ℝ] TimeL2 T F)
    (hP : ‖P‖ ≤ 1) (hRefl : ∀ v : TimeL2 T F, ‖v - (2 : ℝ) • P v‖ = ‖v‖)
    (u G : TimeL2 T F) :
    ‖P G + (D u - (2 : ℝ) • P (D u)) + P (B u)‖ ≤ ‖G‖ + (‖D‖ + ‖B‖) * ‖u‖ := by
  have hContract (v : TimeL2 T F) : ‖P v‖ ≤ ‖v‖ :=
    (P.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq (one_mul _))
  have h₁ := norm_add_le (P G + (D u - (2 : ℝ) • P (D u))) (P (B u))
  have h₂ := norm_add_le (P G) (D u - (2 : ℝ) • P (D u))
  rw [hRefl] at h₂
  rw [add_mul]
  linarith only [h₁,h₂,hContract G,(hContract (B u)).trans (B.le_opNorm u), D.le_opNorm u]

end ChaplyginBlowup.Variational
