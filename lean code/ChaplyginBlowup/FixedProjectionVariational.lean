import ChaplyginBlowup.Variational
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A coercive linear equation on the range of a fixed orthogonal projector. -/

noncomputable section

open Filter InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The projected equation has the coercivity bound in the original ambient norm. -/
theorem fixedProjection_solution_bound (W : Submodule ℝ H) [CompleteSpace W] (A : H →L[ℝ] H)
    {κ : ℝ} (hco : ∀ y ∈ W, κ * ‖y‖ ^ 2 ≤ ⟪A y,y⟫)
    {g y : H} (hy : y ∈ W) (he : W.starProjection (A y) = W.starProjection g) :
    κ * ‖y‖ ≤ ‖W.starProjection g‖ := by
  by_cases h0 : y = 0
  · simp [h0]
  have hInner := W.starProjection_inner_eq_zero (A y) y hy
  rw [inner_sub_left, sub_eq_zero, he] at hInner
  have h := calc
    (κ * ‖y‖) * ‖y‖ = κ * ‖y‖ ^ 2 := by ring
    _ ≤ ⟪A y,y⟫ := hco y hy
    _ = ⟪W.starProjection g,y⟫ := hInner
    _ ≤ ‖W.starProjection g‖ * ‖y‖ := real_inner_le_norm _ _
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h0)).mp h

omit [CompleteSpace H] in
set_option maxHeartbeats 1300000 in
/-- The coercive equation has a unique solution in the fixed closed subspace. -/
theorem exists_fixedProjection_solution (W : Submodule ℝ H) [CompleteSpace W] (A : H →L[ℝ] H)
    {κ : ℝ} (hκ : 0 < κ) (hco : ∀ y ∈ W, κ * ‖y‖ ^ 2 ≤ ⟪A y,y⟫) (g : H) :
    ∃ y : W, W.starProjection (A y) = W.starProjection g ∧
      κ * ‖(y : H)‖ ≤ ‖W.starProjection g‖ ∧
      ∀ z : W, W.starProjection (A z) = W.starProjection g → z = y := by
  let B := (innerSL ℝ (E := H)).bilinearComp (A.comp W.subtypeL) W.subtypeL
  let ℓ := (innerSL ℝ (E := H) g).comp W.subtypeL
  have hB (x z : W) : B x z = ⟪A (x : H),(z : H)⟫ := rfl
  have hℓ (z : W) : ℓ z = ⟪g,(z : H)⟫ := rfl
  have hCo (x : W) : κ * ‖x‖ ^ 2 ≤ B x x := by
    rw [hB]; exact hco x x.property
  obtain ⟨y,hy,_,hUniq⟩ := lax_milgram B hκ hCo ℓ
  have hInner (v w : H) (hw : w ∈ W) : ⟪v,w⟫ = ⟪W.starProjection v,w⟫ := by
    have h := W.starProjection_inner_eq_zero v w hw
    rwa [inner_sub_left, sub_eq_zero] at h
  have hP : W.starProjection (A y) = W.starProjection g := by
    symm
    apply W.eq_starProjection_of_mem_of_inner_eq_zero (W.starProjection_apply_mem (A y))
    intro w hw
    rw [inner_sub_left, ← hInner (A y) w hw]
    exact sub_eq_zero.mpr ((hB y ⟨w,hw⟩).symm.trans
      ((hy ⟨w,hw⟩).trans (hℓ ⟨w,hw⟩))).symm
  refine ⟨y,hP,fixedProjection_solution_bound W A hco y.property hP,?_⟩
  intro z hz
  apply hUniq z
  intro w
  rw [hB,hℓ,hInner (A z) w w.property,hz,← hInner g w w.property]

omit [CompleteSpace H] in
/-- The actual finite difference of the projected equation has the
coefficient difference acting on the translated solution. -/
theorem fixedProjection_difference_equation (W : Submodule ℝ H) [CompleteSpace W]
    (A Ashift shift : H →L[ℝ] H)
    (hComm : ∀ f, shift (W.starProjection f) = W.starProjection (shift f))
    (hProduct : ∀ f, shift (A f) = Ashift (shift f)) (h : ℝ) {y g : H}
    (he : W.starProjection (A y) = W.starProjection g) :
    let delta (f : H) := h⁻¹ • (shift f - f)
    let coefficientError := h⁻¹ • (Ashift (shift y) - A (shift y))
    W.starProjection (A (delta y)) = W.starProjection (delta g - coefficientError) := by
  intro delta coefficientError
  have ht : W.starProjection (Ashift (shift y)) = W.starProjection (shift g) := by
    rw [← hProduct, ← hComm, he, hComm]
  dsimp only [delta, coefficientError]
  simp only [map_smul,map_sub, smul_sub, ← ht, ← he]
  abel

omit [CompleteSpace H] in
/-- Uniform difference-quotient estimates follow from the exact constrained
equation and the ordinary projection contraction. -/
theorem fixedProjection_difference_norm_le (W : Submodule ℝ H) [CompleteSpace W]
    (A Ashift shift : H →L[ℝ] H)
    (hComm : ∀ f, shift (W.starProjection f) = W.starProjection (shift f))
    (hProduct : ∀ f, shift (A f) = Ashift (shift f)) (h : ℝ) {y g : H}
    (hy : y ∈ W) (hShift : shift y ∈ W) (he : W.starProjection (A y) = W.starProjection g)
    {κ : ℝ} (hco : ∀ y ∈ W, κ * ‖y‖ ^ 2 ≤ ⟪A y,y⟫) :
    let delta (f : H) := h⁻¹ • (shift f - f)
    let coefficientError := h⁻¹ • (Ashift (shift y) - A (shift y))
    κ * ‖delta y‖ ≤ ‖W.starProjection (delta g)‖ + ‖coefficientError‖ := by
  intro delta coefficientError
  have hDelta : delta y ∈ W := W.smul_mem _ (W.sub_mem hShift hy)
  have hDif := fixedProjection_difference_equation W A Ashift shift hComm hProduct h he
  calc
    _ ≤ ‖W.starProjection (delta g - coefficientError)‖ :=
      fixedProjection_solution_bound W A hco hDelta hDif
    _ ≤ ‖W.starProjection (delta g)‖ + ‖W.starProjection coefficientError‖ := by
      rw [map_sub]; exact norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl (W.norm_starProjection_apply_le _)


omit [CompleteSpace H] in
/-- The same coercivity controls the difference of the solutions for two
coefficients and two sources in the fixed subspace. -/
theorem fixedProjection_sub_solution_bound (W : Submodule ℝ H) [CompleteSpace W]
    (A B : H →L[ℝ] H) {κ : ℝ} (hco : ∀ y ∈ W, κ * ‖y‖ ^ 2 ≤ ⟪A y,y⟫)
    {u v f g : H} (hu : u ∈ W) (hv : v ∈ W)
    (hU : W.starProjection (A u) = W.starProjection f)
    (hV : W.starProjection (B v) = W.starProjection g) :
    κ * ‖u - v‖ ≤ ‖W.starProjection (f - g)‖ + ‖(A - B) v‖ := by
  let c := (A - B) v
  have he : W.starProjection (A (u - v)) = W.starProjection ((f - g) - c) := by
    simp only [c,map_sub,sub_apply,hU,hV]
    abel
  calc
    _ ≤ ‖W.starProjection ((f - g) - c)‖ :=
      fixedProjection_solution_bound W A hco (W.sub_mem hu hv) he
    _ ≤ ‖W.starProjection (f - g)‖ + ‖W.starProjection c‖ := by
      rw [map_sub]
      exact norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl (W.norm_starProjection_apply_le c)

/-- The projected equation passes to weak Hilbert limits of both inputs. -/
theorem fixedProjection_eq_of_weak_limits (W : Submodule ℝ H) [CompleteSpace W] (A : H →L[ℝ] H)
    {x y : H} {xₙ yₙ : ℕ → H}
    (hx : ∀ v : H, Tendsto (fun n => ⟪xₙ n,v⟫) atTop (𝓝 ⟪x,v⟫))
    (hy : ∀ v : H, Tendsto (fun n => ⟪yₙ n,v⟫) atTop (𝓝 ⟪y,v⟫))
    (hEq : ∀ n, W.starProjection (A (xₙ n)) = W.starProjection (yₙ n)) :
    W.starProjection (A x) = W.starProjection y := by
  let P := W.starProjection
  let L := P.comp A
  apply ext_inner_right ℝ
  intro v
  have hX : Tendsto (fun n => ⟪L (xₙ n),v⟫) atTop (𝓝 ⟪L x,v⟫) := by
    simpa only [adjoint_inner_right] using hx (L.adjoint v)
  have hY : Tendsto (fun n => ⟪P (yₙ n),v⟫) atTop (𝓝 ⟪P y,v⟫) := by
    simpa only [adjoint_inner_right] using hy (P.adjoint v)
  have he : (fun n => ⟪L (xₙ n),v⟫) = (fun n => ⟪P (yₙ n),v⟫) :=
    funext fun n => congrArg (fun z : H => ⟪z,v⟫) (hEq n)
  rw [he] at hX
  exact tendsto_nhds_unique hX hY

end ChaplyginBlowup.Variational
