import ChaplyginBlowup.OpenAIGeometry.SmoothTimePaths
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.Basis

/- Source: OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
   Euler/FinitePathTensor.lean and Euler/FinitePathTensorIntegral.lean.
   Apache License 2.0. The integral uses the project's existing trace extension. -/

/-! A continuous multilinear map with continuous-path values gives a
genuine continuous path of tensors. Finite spatial coordinates establish
continuity; the actual operator norm is preserved without a coordinate
count in the bound. -/

noncomputable section


open scoped ContDiff

namespace EulerFinitePathTensor

variable {K E V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def coordinates (n : ℕ) :
    (E [×n]→L[ℝ] V) →L[ℝ] ((Fin n → Fin (Module.finrank ℝ E)) → V) :=
  ContinuousLinearMap.pi (fun w =>
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear
      (fun i => Module.finBasis ℝ E (w i)))

omit [FiniteDimensional ℝ V] in
private theorem coordinates_injective (n : ℕ) :
    Function.Injective (coordinates (E := E) (V := V) n) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin n => Module.finBasis ℝ E)
  intro w
  exact congrFun h w

private def reassembly (n : ℕ) :
    ((Fin n → Fin (Module.finrank ℝ E)) → V) →L[ℝ] (E [×n]→L[ℝ] V) :=
  ((coordinates (E := E) (V := V) n).toLinearMap.leftInverse).toContinuousLinearMap

private theorem reassembly_coordinates (n : ℕ) (A : E [×n]→L[ℝ] V) :
    reassembly n (coordinates n A) = A :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (coordinates_injective n)) A

def tensorPath (n : ℕ) (A : E [×n]→L[ℝ] C(K,V)) : C(K, E [×n]→L[ℝ] V) where
  toFun t := reassembly n (fun w => A (fun i => Module.finBasis ℝ E (w i)) t)
  continuous_toFun := (reassembly (E := E) (V := V) n).continuous.comp
    (continuous_pi (fun w => (A (fun i => Module.finBasis ℝ E (w i))).continuous))

omit [CompactSpace K] in
theorem tensorPath_eq (n : ℕ) (A : E [×n]→L[ℝ] C(K,V)) (t : K) :
    tensorPath n A t = (ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A := by
  change reassembly n
    (coordinates n ((ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A)) = _
  exact reassembly_coordinates n _

omit [CompactSpace K] in
@[simp] theorem tensorPath_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K,V))
    (t : K) (v : Fin n → E) : tensorPath n A t v = A v t := by
  rw [tensorPath_eq]
  rfl

theorem tensorPath_norm_le (n : ℕ) (A : E [×n]→L[ℝ] C(K,V)) :
    ‖tensorPath n A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A)
  intro v
  rw [tensorPath_apply]
  exact ((A v).norm_coe_le_norm t).trans (A.le_opNorm v)

def tensorPathLinear (n : ℕ) :
    (E [×n]→L[ℝ] C(K,V)) →ₗ[ℝ] C(K, E [×n]→L[ℝ] V) where
  toFun := tensorPath n
  map_add' A B := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, add_apply, ContinuousMap.add_apply]
  map_smul' c A := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, smul_apply,
      ContinuousMap.smul_apply, RingHom.id_apply]

def tensorPathMap (n : ℕ) :
    (E [×n]→L[ℝ] C(K,V)) →L[ℝ] C(K, E [×n]→L[ℝ] V) where
  toLinearMap := tensorPathLinear n
  cont := AddMonoidHomClass.continuous_of_bound (tensorPathLinear (K := K) (E := E) (V := V) n)
    1 (fun A => by
      change ‖tensorPath n A‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using tensorPath_norm_le n A)

@[simp] theorem tensorPathMap_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K,V))
    (t : K) (v : Fin n → E) : tensorPathMap n A t v = A v t := tensorPath_apply n A t v

theorem tensorPath_iteratedFDeriv (f : E → C(K,V)) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : E) (t : K) :
    tensorPathMap n (iteratedFDeriv ℝ n f x) t =
      iteratedFDeriv ℝ n (fun y => f y t) x := by
  change tensorPath n (iteratedFDeriv ℝ n f x) t = _
  rw [tensorPath_eq]
  exact ((ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left
    ((contDiff_infty.mp hf n).contDiffAt) (i := n) le_rfl).symm

end EulerFinitePathTensor

/-! The actual tensor-path map commutes with the initial value and the
Bochner time integral. These identities permit differentiation of a
path-space integral equation at every spatial order. -/

noncomputable section


namespace EulerFinitePathTensor

open Set EulerContinuousTimeIntegral ChaplyginBlowup.TimeSobolev

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem tensorPath_const {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (n : ℕ) (A : E [×n]→L[ℝ] V) :
    tensorPathMap n ((ContinuousLinearMap.const ℝ K).compContinuousMultilinearMap A) =
      (ContinuousLinearMap.const ℝ K) A := by
  apply ContinuousMap.ext
  intro t
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensorPathMap_apply]
  rfl

theorem tensorPath_integral (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (A : E [×n]→L[ℝ] C(Icc (0 : ℝ) T,V)) :
    tensorPathMap n ((integral T hT).compContinuousMultilinearMap A) =
      integral T hT (tensorPathMap n A) := by
  apply ContinuousMap.ext
  intro t
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensorPathMap_apply]
  let ev : (E [×n]→L[ℝ] V) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear v
  change (∫ s in (0 : ℝ)..(t : ℝ), traceExtension hT (A v) s) =
    ev (∫ s in (0 : ℝ)..(t : ℝ), traceExtension hT (tensorPathMap n A) s)
  have he : traceExtension hT (A v) =
      fun s => ev (traceExtension hT (tensorPathMap n A) s) := by
    funext s
    change A v (projIcc 0 T hT s) = tensorPathMap n A (projIcc 0 T hT s) v
    rw [tensorPathMap_apply]
  rw [he]
  exact ev.intervalIntegral_comp_comm
    (((tensorPathMap n A).continuous.comp continuous_projIcc).intervalIntegrable 0 t)

end EulerFinitePathTensor
