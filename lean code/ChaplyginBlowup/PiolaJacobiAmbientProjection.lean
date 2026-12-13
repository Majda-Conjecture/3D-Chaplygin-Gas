import ChaplyginBlowup.JacobiFixedProjection
import ChaplyginBlowup.TimeConstrainedPrimitive

/-! The fixed Jacobi equation on the ambient Hilbert space with both constraints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {T : ℝ}

/-- Evaluating the fixed operator against a time derivative recovers the
kinetic and drift forms with the actual time primitive as the test. -/
theorem piolaJacobiOperator_pairing (hT : 0 < T)
    (U : TimeL2 T E →L[ℝ] TimeL2 T F) (A B : TimeL2 T F →L[ℝ] TimeL2 T F)
    (y z : TimeL2 T E) :
    ⟪piolaJacobiOperator hT.le U A B y,z⟫ =
      ⟪U y,U z⟫ + ⟪(A.adjoint-A+B) (U y),U (timeForwardIntegral hT.le z)⟫ := by
  simp only [piolaJacobiOperator,add_apply,comp_apply,inner_add_left,
    ← timeForwardIntegral_adjoint hT,adjoint_inner_left]

/-- The two variational sources pair with the derivative and primitive of
the same fixed test. -/
theorem piolaJacobiSource_pairing (hT : 0 < T)
    (U : TimeL2 T E →L[ℝ] TimeL2 T F) (A : TimeL2 T F →L[ℝ] TimeL2 T F)
    (G₀ G₁ : TimeL2 T F) (z : TimeL2 T E) :
    ⟪piolaJacobiSource hT.le U A G₀ G₁,z⟫ =
      ⟪G₁,U z⟫ + ⟪A.adjoint G₁-G₀,U (timeForwardIntegral hT.le z)⟫ := by
  simp only [piolaJacobiSource,inner_add_left,← timeForwardIntegral_adjoint hT,adjoint_inner_left]

set_option maxHeartbeats 2600000 in
/-- The original tests give the same equation in the ambient space with the
orthogonal projection onto the intersection of the two constraints. -/
theorem piolaJacobiOperator_eq_meanZeroTimeProjection (hT : 0 < T)
    (V : Submodule ℝ E) [CompleteSpace V]
    (U : TimeL2 T E →L[ℝ] TimeL2 T F) (A B : TimeL2 T F →L[ℝ] TimeL2 T F)
    (G₀ G₁ : TimeL2 T F) (η : Graph T E)
    (hη : η ∈ H10 (E := E) T ∧ η.fst ∈ timeSubspace V T)
    (hWeak : let u := U η.snd
      let f := G₀ - A.adjoint G₁ - (A - A.adjoint - B) u
      ∀ θ : Graph T E, θ ∈ H10 (E := E) T → θ.fst ∈ timeSubspace V T →
        ⟪u - G₁,U θ.snd⟫ + ⟪f,U θ.fst⟫ = 0) :
    let W := meanZeroTimeSubspace hT.le V
    η.snd ∈ W ∧ W.starProjection (piolaJacobiOperator hT.le U A B η.snd) =
      W.starProjection (piolaJacobiSource hT.le U A G₀ G₁) := by
  intro W
  have hY := (H10_timeSubspace_iff_primitive hT V η).mp hη
  refine ⟨hY.1,?_⟩
  symm
  apply W.eq_starProjection_of_mem_of_inner_eq_zero (W.starProjection_apply_mem _)
  intro d hd
  have hInner := W.starProjection_inner_eq_zero (piolaJacobiOperator hT.le U A B η.snd) d hd
  rw [inner_sub_left,sub_eq_zero] at hInner
  rw [inner_sub_left, ← hInner]
  let θ : Graph T E := WithLp.toLp 2 (timeForwardIntegral hT.le d,d)
  have hθ := (H10_timeSubspace_iff_primitive hT V θ).mpr ⟨hd,rfl⟩
  have he := hWeak θ hθ.1 hθ.2
  change ⟪U η.snd - G₁,U d⟫ + ⟪G₀ - A.adjoint G₁ - (A - A.adjoint - B) (U η.snd),
    U (timeForwardIntegral hT.le d)⟫ = 0 at he
  rw [piolaJacobiSource_pairing hT,piolaJacobiOperator_pairing hT]
  simp only [inner_sub_left,inner_add_left,sub_apply,add_apply,adjoint_inner_left] at he ⊢
  linarith only [he]

set_option maxHeartbeats 3200000 in
/-- A projected solution on the fixed subspace satisfies all of the original
two-source tests on the corresponding zero-endpoint time graph. -/
theorem piolaJacobiWeak_of_meanZeroTimeProjection (hT : 0 < T)
    (V : Submodule ℝ E) [CompleteSpace V]
    (U : TimeL2 T E →L[ℝ] TimeL2 T F) (A B : TimeL2 T F →L[ℝ] TimeL2 T F)
    (G₀ G₁ : TimeL2 T F) (y : TimeL2 T E)
    (hProjection : (meanZeroTimeSubspace hT.le V).starProjection (piolaJacobiOperator hT.le U A B y) =
      (meanZeroTimeSubspace hT.le V).starProjection (piolaJacobiSource hT.le U A G₀ G₁)) :
    let u := U y
    let f := G₀ - A.adjoint G₁ - (A - A.adjoint - B) u
    ∀ θ : Graph T E, θ ∈ H10 (E := E) T → θ.fst ∈ timeSubspace V T →
      ⟪u - G₁,U θ.snd⟫ + ⟪f,U θ.fst⟫ = 0 := by
  intro u f θ hθ hθV
  let W := meanZeroTimeSubspace hT.le V
  let L := piolaJacobiOperator hT.le U A B y
  let g := piolaJacobiSource hT.le U A G₀ G₁
  obtain ⟨hd,hPrimitive⟩ := (H10_timeSubspace_iff_primitive hT V θ).mp ⟨hθ,hθV⟩
  have hL := W.starProjection_inner_eq_zero L θ.snd hd
  have hg := W.starProjection_inner_eq_zero g θ.snd hd
  rw [inner_sub_left,sub_eq_zero] at hL hg
  have h : ⟪L,θ.snd⟫ = ⟪g,θ.snd⟫ :=
    hL.trans ((congrArg (fun q => ⟪q,θ.snd⟫) hProjection).trans hg.symm)
  rw [hPrimitive]
  simp only [L,g,piolaJacobiOperator_pairing hT,piolaJacobiSource_pairing hT,
    add_apply,sub_apply,inner_add_left,inner_sub_left,adjoint_inner_left] at h
  simp only [u,f,sub_apply,adjoint_inner_left,inner_sub_left]
  linarith only [h]

end ChaplyginBlowup.Variational
