/- Adapted from OpenAI, NavierStokesAndEuler, Euler/EulerProof.lean, revision
f9e8bc5b38b6e212696e8a30e3e91517af887bbd, under Apache-2.0. See ThirdParty/OpenAI-LICENSE.txt.
This adaptation uses the present Euler equation's divergence and space. -/
import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Vector potential identities for constructing the divergence-free background flow. -/
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace ChaplyginBlowup.VectorPotential

/-- The trace of a continuous linear map, written in the standard Euclidean coordinates. -/
noncomputable def coordinateTrace : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single i 1))

/-- The coordinate formula is exactly the basis-independent linear-algebraic trace. -/
theorem coordinateTrace_eq_linearTrace (A : Space →L[ℝ] Space) :
    coordinateTrace A = LinearMap.trace ℝ Space A.toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [coordinateTrace, Matrix.trace, LinearMap.toMatrix_apply]

theorem divergence_eq_coordinate_sum (f : Space → Space) (x : Space) :
    divergence f x = ∑ i : Fin 3, (fderiv ℝ f x (EuclideanSpace.single i 1)) i := rfl

/-- The ordinary coordinate derivative, evaluated using the Fréchet derivative. -/
def partialDerivative (f : Space → ℝ) (i : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The three-dimensional curlComponents of a vector potential in standard coordinates. -/
def curlComponents (ψ : Fin 3 → Space → ℝ) (x : Space) : Space :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
    (fun i => partialDerivative (ψ (i + 2)) (i + 1) x -
      partialDerivative (ψ (i + 1)) (i + 2) x)

@[simp] theorem curl_apply (ψ : Fin 3 → Space → ℝ) (x : Space) (i : Fin 3) :
    curlComponents ψ x i = partialDerivative (ψ (i + 2)) (i + 1) x -
      partialDerivative (ψ (i + 1)) (i + 2) x := rfl

theorem contDiff_partialDerivative (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDerivative f i) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_curl (ψ : Fin 3 → Space → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    ContDiff ℝ ∞ (curlComponents ψ) := by
  apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.contDiff.comp
  exact contDiff_pi.mpr (fun i =>
    (contDiff_partialDerivative _ (hψ _) _).sub (contDiff_partialDerivative _ (hψ _) _))

theorem partialDerivative_comm (f : Space → ℝ) (hf : ContDiff ℝ 2 f)
    (i j : Fin 3) (x : Space) :
    partialDerivative (partialDerivative f i) j x =
      partialDerivative (partialDerivative f j) i x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have he (a b : Fin 3) : partialDerivative (partialDerivative f a) b x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    unfold partialDerivative
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp)).eq _ _

theorem fderiv_coordinate (f : Space → Space) (x : Space)
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) (v : Space) :
    fderiv ℝ (fun y => f y i) x v = (fderiv ℝ f x v) i := by
  have he : HasFDerivAt (fun y => f y i)
      ((EuclideanSpace.proj i).comp (fderiv ℝ f x)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f x) i).comp x hf.hasFDerivAt
  rw [he.fderiv]
  rfl

theorem divergence_curl (ψ : Fin 3 → Space → ℝ)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (x : Space) : divergence (curlComponents ψ) x = 0 := by
  have hc : DifferentiableAt ℝ (curlComponents ψ) x :=
    ((contDiff_curl ψ hψ).differentiable (by simp)).differentiableAt
  have hp (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
      DifferentiableAt ℝ (partialDerivative f i) x :=
    ((contDiff_partialDerivative f hf i).differentiable (by simp)).differentiableAt
  have he (i : Fin 3) : (fderiv ℝ (curlComponents ψ) x (EuclideanSpace.single i 1)) i =
      partialDerivative (partialDerivative (ψ (i + 2)) (i + 1)) i x -
        partialDerivative (partialDerivative (ψ (i + 1)) (i + 2)) i x := by
    rw [← fderiv_coordinate _ _ hc i]
    simp only [curl_apply]
    have hd : HasFDerivAt
        (fun y => partialDerivative (ψ (i + 2)) (i + 1) y -
          partialDerivative (ψ (i + 1)) (i + 2) y)
        (fderiv ℝ (partialDerivative (ψ (i + 2)) (i + 1)) x -
          fderiv ℝ (partialDerivative (ψ (i + 1)) (i + 2)) x) x :=
      (hp _ (hψ _) _).hasFDerivAt.sub (hp _ (hψ _) _).hasFDerivAt
    rw [hd.fderiv]
    rfl
  rw [divergence_eq_coordinate_sum, Fin.sum_univ_three, he, he, he]
  change partialDerivative (partialDerivative (ψ 2) 1) 0 x -
    partialDerivative (partialDerivative (ψ 1) 2) 0 x +
    (partialDerivative (partialDerivative (ψ 0) 2) 1 x -
    partialDerivative (partialDerivative (ψ 2) 0) 1 x) +
    (partialDerivative (partialDerivative (ψ 1) 0) 2 x -
    partialDerivative (partialDerivative (ψ 0) 1) 2 x) = 0
  have hfinite (i : Fin 3) (n : ℕ) : ContDiff ℝ n (ψ i) := (hψ i).of_le (mod_cast le_top)
  have htwo (i : Fin 3) : ContDiff ℝ 2 (ψ i) := hfinite i 2
  rw [partialDerivative_comm (ψ 2) (htwo 2) 1 0 x,
    partialDerivative_comm (ψ 0) (htwo 0) 2 1 x,
    partialDerivative_comm (ψ 1) (htwo 1) 0 2 x]
  ring

theorem tsupport_curl_subset (ψ : Fin 3 → Space → ℝ) (K : Set Space)
    (hK : IsClosed K) (hψ : ∀ i, tsupport (ψ i) ⊆ K) :
    tsupport (curlComponents ψ) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hnot
  have hzero : curlComponents ψ x = 0 := by
    ext i
    have h₁ : x ∉ tsupport (ψ (i + 2)) := fun h => hnot (hψ _ h)
    have h₂ : x ∉ tsupport (ψ (i + 1)) := fun h => hnot (hψ _ h)
    simp [curl_apply, partialDerivative, fderiv_of_notMem_tsupport ℝ h₁,
      fderiv_of_notMem_tsupport ℝ h₂]
  exact hx hzero

theorem hasCompactSupport_curl (ψ : Fin 3 → Space → ℝ) (K : Set Space)
    (hK : IsCompact K) (hψ : ∀ i, tsupport (ψ i) ⊆ K) :
    HasCompactSupport (curlComponents ψ) :=
  hK.of_isClosed_subset (isClosed_tsupport _) (tsupport_curl_subset ψ K hK.isClosed hψ)

theorem partialDerivative_odd_of_even (f : Space → ℝ) (hf : Differentiable ℝ f)
    (heven : ∀ x, f (-x) = f x) (i : Fin 3) (x : Space) :
    partialDerivative f i (-x) = -partialDerivative f i x := by
  have he : (fun y => f (-y)) = f := funext heven
  have hd : HasFDerivAt (fun y => f (-y))
      ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ Space)) x :=
    (hf (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have hv := congrArg (fun A : Space →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hd.fderiv
  rw [he] at hv
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg] at hv
  exact neg_eq_iff_eq_neg.mp hv.symm

theorem odd_curl_of_even (ψ : Fin 3 → Space → ℝ)
    (hψ : ∀ i, Differentiable ℝ (ψ i)) (heven : ∀ i x, ψ i (-x) = ψ i x) (x : Space) :
    curlComponents ψ (-x) = -curlComponents ψ x := by
  ext i
  simp only [curl_apply, PiLp.neg_apply,
    partialDerivative_odd_of_even _ (hψ _) (heven _) _ _]
  ring

/-- The vector potential `-x × (L x) / 3` in cyclic coordinates. -/
def linearPotential (L : Space →L[ℝ] Space) (i : Fin 3) (x : Space) : ℝ :=
  (-1 / 3 : ℝ) * (x (i + 1) * (L x) (i + 2) - x (i + 2) * (L x) (i + 1))

theorem contDiff_linearPotential (L : Space →L[ℝ] Space) (i : Fin 3) :
    ContDiff ℝ ∞ (linearPotential L i) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff
  have hL (j : Fin 3) : ContDiff ℝ ∞ (fun x : Space => L x j) := (hc j).comp L.contDiff
  exact contDiff_const.mul (((hc _).mul (hL _)).sub ((hc _).mul (hL _)))

theorem linearPotential_even (L : Space →L[ℝ] Space) (i : Fin 3) (x : Space) :
    linearPotential L i (-x) = linearPotential L i x := by
  simp [linearPotential, map_neg, PiLp.neg_apply]

theorem partialDerivative_linearPotential (L : Space →L[ℝ] Space) (i j : Fin 3)
    (x : Space) :
    partialDerivative (linearPotential L i) j x =
      -((EuclideanSpace.single j (1 : ℝ) : Space) (i + 1) * (L x) (i + 2) +
        x (i + 1) * (L (EuclideanSpace.single j 1)) (i + 2) -
        ((EuclideanSpace.single j (1 : ℝ) : Space) (i + 2) * (L x) (i + 1) +
        x (i + 2) * (L (EuclideanSpace.single j 1)) (i + 1))) / 3 := by
  have hc (a : Fin 3) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x a
  have hL (a : Fin 3) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (L x) a).comp x L.hasFDerivAt
  have hd := (((hc (i + 1)).mul (hL (i + 2))).sub
    ((hc (i + 2)).mul (hL (i + 1)))).const_mul (-1 / 3 : ℝ)
  change HasFDerivAt (linearPotential L i) _ x at hd
  unfold partialDerivative
  rw [hd.fderiv]
  simp only [sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, PiLp.proj_apply, smul_eq_mul]
  ring

theorem curl_linearPotential (L : Space →L[ℝ] Space) (x : Space) :
    curlComponents (linearPotential L) x = L x -
      (LinearMap.trace ℝ Space L.toLinearMap / 3) • x := by
  have hx : (∑ j : Fin 3, x j • (EuclideanSpace.single j 1 : Space)) = x := by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hL (i : Fin 3) : (L x) i =
      ∑ j : Fin 3, x j * (L (EuclideanSpace.single j 1)) i := by
    nth_rw 1 [← hx]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [← coordinateTrace_eq_linearTrace]
  ext i
  fin_cases i <;>
    simp [curl_apply, partialDerivative_linearPotential, coordinateTrace,
      Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hL] <;> ring

theorem curl_linearPotential_of_trace_zero (L : Space →L[ℝ] Space)
    (hL : LinearMap.trace ℝ Space L.toLinearMap = 0) (x : Space) :
    curlComponents (linearPotential L) x = L x := by
  rw [curl_linearPotential, hL, zero_div, zero_smul, sub_zero]

theorem curl_congr_nhds (ψ φ : Fin 3 → Space → ℝ) (x : Space)
    (h : ∀ i, ψ i =ᶠ[nhds x] φ i) : curlComponents ψ x = curlComponents φ x := by
  ext i
  simp only [curl_apply, partialDerivative, (h (i + 2)).fderiv_eq,
    (h (i + 1)).fderiv_eq]

/-- The coordinate formula for the curl agrees with the three-dimensional velocity curl used in the equations. -/
theorem agrees_with_curl {v : Space → Space} {x : Space} (hv : DifferentiableAt ℝ v x) :
    curlComponents (fun i y => v y i) x = ChaplyginBlowup.curl v x := by
  ext i
  fin_cases i <;> simp [curl_apply, partialDerivative, fderiv_coordinate v x hv,
    ChaplyginBlowup.curl, axis]

/-- Multiply the vector potential by the cutoff and take its curl to obtain the localized velocity. -/
def localized (χ : Space → ℝ) (L : Space →L[ℝ] Space) : Space → Space :=
  curlComponents (fun i x => χ x * linearPotential L i x)

theorem localized_smooth {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (L : Space →L[ℝ] Space) :
    ContDiff ℝ ∞ (localized χ L) :=
  contDiff_curl _ (fun i => hχ.mul (contDiff_linearPotential L i))

theorem localized_divergence {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (L : Space →L[ℝ] Space) (x : Space) :
    divergence (localized χ L) x = 0 :=
  divergence_curl _ (fun i => hχ.mul (contDiff_linearPotential L i)) x

theorem localized_compact {χ : Space → ℝ} (hχ : HasCompactSupport χ) (L : Space →L[ℝ] Space) :
    HasCompactSupport (localized χ L) :=
  hasCompactSupport_curl _ _ hχ (fun _ => tsupport_mul_subset_left)

theorem localized_odd {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (L : Space →L[ℝ] Space) (x : Space) : localized χ L (-x) = -localized χ L x :=
  odd_curl_of_even _ (fun i => (hχ.mul (contDiff_linearPotential L i)).differentiable (by simp))
    (fun i y => by simp only [he, linearPotential_even]) x

theorem localized_eq_linear {χ : Space → ℝ} {x : Space} (hχ : χ =ᶠ[𝓝 x] 1)
    {L : Space →L[ℝ] Space} (hL : LinearMap.trace ℝ Space L.toLinearMap = 0) :
    localized χ L x = L x := by
  apply (curl_congr_nhds _ (linearPotential L) x ?_).trans (curl_linearPotential_of_trace_zero _ hL x)
  intro i
  filter_upwards [hχ] with y hy
  rw [hy]
  exact one_mul _

end ChaplyginBlowup.VectorPotential
