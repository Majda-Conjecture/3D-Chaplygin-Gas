import ChaplyginBlowup.FlowTwoTimeDuhamel
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-! The fundamental map acts on the output of each multilinear jet.
This is the same OpenAI Duhamel evolution, lifted through the linear
postcomposition map with its operator-norm bound. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Topology

namespace EulerLinearDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Jet " n => ContinuousMultilinearMap ℝ (fun _ : Fin n => E) E

def jetPostcomposition (n : ℕ) : (E →L[ℝ] E) →L[ℝ] ((Jet n) →L[ℝ] (Jet n)) :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => E) E E

@[simp] theorem jetPostcomposition_apply (n : ℕ) (A : E →L[ℝ] E) (J : Jet n) :
    jetPostcomposition (E := E) n A J = A.compContinuousMultilinearMap J := rfl

theorem norm_jetPostcomposition_apply_le (n : ℕ) (A : E →L[ℝ] E) :
    ‖jetPostcomposition (E := E) n A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro H
  exact A.norm_compContinuousMultilinearMap_le H

private theorem jetPostcomposition_comp (n : ℕ) (A B : E →L[ℝ] E) :
    jetPostcomposition (E := E) n (A.comp B) =
      (jetPostcomposition (E := E) n A).comp (jetPostcomposition (E := E) n B) := by
  apply ContinuousLinearMap.ext
  intro H
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

private theorem jetPostcomposition_id (n : ℕ) :
    jetPostcomposition (E := E) n (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ (Jet n) := by
  apply ContinuousLinearMap.ext
  intro H
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

/-- Apply the real chain rule with the operator-norm structures of
the range spaces. The lifted function is continuous by its norm bound. -/
private theorem map_timeDerivative_of_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : V → W)
    (hAdd : ∀ x y, J (x+y) = J x+J y)
    (hSmul : ∀ (a : ℝ) (x : V), J (a • x) = a • J x)
    (hNorm : ∀ x, ‖J x‖ ≤ ‖x‖)
    {f : ℝ → V} {df : V} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f df s t) :
    HasDerivWithinAt (fun r => J (f r)) (J df) s t := by
  let L : V →ₗ[ℝ] W :=
    { toFun := J
      map_add' := hAdd
      map_smul' := hSmul }
  have hL (x : V) : L x = J x := rfl
  let A := L.mkContinuous 1 (fun x => by
    rw [hL x,one_mul]
    exact hNorm x)
  exact A.hasFDerivAt.comp_hasDerivWithinAt t hf

namespace Evolution

variable [CompleteSpace E] {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0:ℝ) T,E →L[ℝ] E)}

def jetEvolution (U : Evolution T hT B) (n : ℕ) :
    Evolution T hT ⟨fun t => jetPostcomposition (E := E) n (B t),
      (jetPostcomposition (E := E) n).continuous.comp B.continuous⟩ where
  forward := ⟨fun t => jetPostcomposition (E := E) n (U.forward t),
    (jetPostcomposition (E := E) n).continuous.comp U.forward.continuous⟩
  backward := ⟨fun t => jetPostcomposition (E := E) n (U.backward t),
    (jetPostcomposition (E := E) n).continuous.comp U.backward.continuous⟩
  forward_backward t := by
    change (jetPostcomposition (E := E) n (U.forward t)).comp
      (jetPostcomposition (E := E) n (U.backward t)) = _
    rw [← jetPostcomposition_comp,U.forward_backward t,jetPostcomposition_id]
  backward_forward t := by
    change (jetPostcomposition (E := E) n (U.backward t)).comp
      (jetPostcomposition (E := E) n (U.forward t)) = _
    rw [← jetPostcomposition_comp,U.backward_forward t,jetPostcomposition_id]
  derivative t := by
    let J (A : E →L[ℝ] E) := jetPostcomposition (E := E) n A
    have hAdd (A A' : E →L[ℝ] E) : J (A+A') = J A+J A' := by
      apply ContinuousLinearMap.ext
      intro H
      apply ContinuousMultilinearMap.ext
      intro x
      rfl
    have hSmul (a : ℝ) (A : E →L[ℝ] E) : J (a • A) = a • J A := by
      apply ContinuousLinearMap.ext
      intro H
      apply ContinuousMultilinearMap.ext
      intro x
      rfl
    have h := map_timeDerivative_of_bound J hAdd hSmul (norm_jetPostcomposition_apply_le n) (U.derivative t)
    change HasDerivWithinAt _ (jetPostcomposition (E := E) n ((B t).comp (U.forward t))) _ _ at h
    rw [jetPostcomposition_comp] at h
    exact h

theorem jetEvolution_propagator (U : Evolution T hT B) (n : ℕ) (s t : Icc (0:ℝ) T) :
    (U.jetEvolution n).propagator t s = jetPostcomposition (E := E) n (U.propagator t s) :=
  (jetPostcomposition_comp n (U.forward t) (U.backward s)).symm

theorem norm_jetEvolution_propagator_le (U : Evolution T hT B) (n : ℕ) (s t : Icc (0:ℝ) T) :
    ‖(U.jetEvolution n).propagator t s‖ ≤ ‖U.propagator t s‖ := by
  rw [U.jetEvolution_propagator]
  exact norm_jetPostcomposition_apply_le _ _

end Evolution
end EulerLinearDuhamel
