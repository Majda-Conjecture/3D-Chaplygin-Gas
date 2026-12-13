import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/- Source: OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
   Apache License 2.0. Generic parts of ContinuousTimeIntegral,
   ContinuousPathCalculus, SmoothTimeField, SmoothTimeSuperposition and
   SmoothImplicitLift. The compact-path extension uses this project's
   existing clamped trace extension. -/

/-!
# Bounded operators on continuous time paths

The multiplier and initial integral are actual continuous linear maps. The
primitive has the prescribed derivative, including the one-sided endpoint
statements, and the uniform bound is exactly the interval length.
-/

noncomputable section


namespace EulerContinuousTimeIntegral

open Set ContinuousLinearMap
open scoped Topology Interval

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise multiplication by an operator-valued continuous path. -/
def multiplierLinear (A : C(K,E →L[ℝ] F)) : C(K,E) →ₗ[ℝ] C(K,F) where
  toFun f := ⟨fun t => A t (f t), A.continuous.clm_apply f.continuous⟩
  map_add' f g := by ext t; exact map_add (A t) (f t) (g t)
  map_smul' r f := by ext t; exact map_smul (A t) r (f t)

/-- The multiplier has the literal coefficient bound. -/
theorem multiplierLinear_bound (A : C(K,E →L[ℝ] F)) (f : C(K,E)) :
    ‖multiplierLinear A f‖ ≤ ‖A‖ * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg f))).2
  intro t
  exact ((A t).le_opNorm (f t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (f.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg A))

/-- The genuine bounded multiplier on continuous time paths. -/
def multiplier (A : C(K,E →L[ℝ] F)) : C(K,E) →L[ℝ] C(K,F) :=
  (multiplierLinear A).mkContinuous ‖A‖ (multiplierLinear_bound A)

@[simp] theorem multiplier_apply (A : C(K,E →L[ℝ] F)) (f : C(K,E)) (t : K) :
    multiplier A f t = A t (f t) := rfl

/-- No derivative-dependent loss enters continuous path multiplication. -/
theorem multiplier_norm (A : C(K,E →L[ℝ] F)) : ‖multiplier A‖ ≤ ‖A‖ :=
  (multiplierLinear A).mkContinuous_norm_le (norm_nonneg A) (multiplierLinear_bound A)

section Primitive

variable [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T)

private abbrev extendPath (f : C(Icc (0 : ℝ) T,E)) : ℝ → E :=
  ChaplyginBlowup.TimeSobolev.traceExtension hT f

private theorem extendPath_continuous (f : C(Icc (0 : ℝ) T,E)) :
    Continuous (extendPath T hT f) := f.continuous.comp continuous_projIcc

/-- The literal zero-initial-time integral. -/
def realIntegral (f : C(Icc (0 : ℝ) T,E)) : ℝ → E :=
  fun t => ∫ s in (0 : ℝ)..t, extendPath T hT f s

/-- The integral has the actual classical derivative. -/
theorem realIntegral_hasDerivAt (f : C(Icc (0 : ℝ) T,E)) (t : ℝ) :
    HasDerivAt (realIntegral T hT f) (extendPath T hT f t) t := by
  have hc := extendPath_continuous T hT f
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The actual integral is a continuous time path. -/
def integralLinear : C(Icc (0 : ℝ) T,E) →ₗ[ℝ] C(Icc (0 : ℝ) T,E) where
  toFun f := ⟨fun t => realIntegral T hT f t,
    ((show Differentiable ℝ (realIntegral T hT f) from fun t =>
      (realIntegral_hasDerivAt T hT f t).differentiableAt).continuous).comp continuous_subtype_val⟩
  map_add' f g := by
    ext t
    exact intervalIntegral.integral_add ((extendPath_continuous T hT f).intervalIntegrable 0 t)
      ((extendPath_continuous T hT g).intervalIntegrable 0 t)
  map_smul' r f := by
    ext t
    exact intervalIntegral.integral_smul r (extendPath T hT f)

/-- The uniform norm of the primitive is bounded by time length times the input norm. -/
theorem integralLinear_bound (f : C(Icc (0 : ℝ) T,E)) :
    ‖integralLinear T hT f‖ ≤ T*‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg f))).2
  intro t
  have hp : ‖realIntegral T hT f t‖ ≤ ‖f‖ * (t : ℝ) := by
    simpa only [realIntegral, extendPath, ChaplyginBlowup.TimeSobolev.traceExtension, sub_zero, abs_of_nonneg t.property.1] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s (_ : s ∈ Ι (0 : ℝ) (t : ℝ)) => f.norm_coe_le_norm (projIcc 0 T hT s)))
  exact hp.trans (by nlinarith [t.property.2, norm_nonneg f])

/-- The zero-initial-time integral as a bounded linear operator. -/
def integral : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (integralLinear T hT).mkContinuous T (integralLinear_bound T hT)

@[simp] theorem integral_apply (f : C(Icc (0 : ℝ) T,E)) (t : Icc (0 : ℝ) T) :
    integral T hT f t = realIntegral T hT f t := rfl

/-- The exact operator bound for the initial primitive. -/
theorem integral_norm : ‖integral (E := E) T hT‖ ≤ T := by
  apply opNorm_le_bound _ hT
  intro f
  exact integralLinear_bound T hT f

@[simp] theorem integral_initial (f : C(Icc (0 : ℝ) T,E)) :
    integral T hT f ⟨0,le_rfl,hT⟩ = 0 := by
  exact intervalIntegral.integral_same

/-- The primitive has the prescribed within-interval derivative at every time. -/
theorem integral_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (integral T hT f)) (f t) (Icc (0 : ℝ) T) t := by
  have hd : HasDerivWithinAt (realIntegral T hT f) (f t) (Icc (0 : ℝ) T) t := by
    simpa only [extendPath, ChaplyginBlowup.TimeSobolev.traceExtension, projIcc_of_mem hT t.property] using
      (realIntegral_hasDerivAt T hT f t).hasDerivWithinAt (s := Icc (0 : ℝ) T)
  apply hd.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, ChaplyginBlowup.TimeSobolev.traceExtension, projIcc_of_mem hT hs, integral_apply]

/-- A path with this derivative is its initial value plus the actual integral. -/
theorem eq_initial_add_integral (f : C(Icc (0 : ℝ) T,E)) (a : ℝ → E)
    (ha : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt a (f t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) : a t = a 0 + integral T hT f t := by
  have hd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => a r - realIntegral T hT f r) 0 (Icc (0 : ℝ) T) s := by
    intro s hs
    have hp := (ha ⟨s,hs⟩).sub (realIntegral_hasDerivAt T hT f s).hasDerivWithinAt
    change HasDerivWithinAt (a - realIntegral T hT f) 0 (Icc (0 : ℝ) T) s
    simpa only [extendPath, ChaplyginBlowup.TimeSobolev.traceExtension, projIcc_of_mem hT hs, sub_self] using hp
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun s hs => by simp) (convex_Icc (0 : ℝ) T)
    (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) t.property
  have he : a t - realIntegral T hT f t = a 0 := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, realIntegral,
      intervalIntegral.integral_same, sub_zero] using hb
  exact sub_eq_iff_eq_add.mp he

end Primitive

end EulerContinuousTimeIntegral

/-!
# Genuine coefficient calculus on continuous path spaces

Pointwise multiplication by an operator-valued continuous path depends
bounded-linearly on that path. Its operator norm, actual parameter
derivatives, and factorial estimates therefore come directly from the
coefficient, with no loss in the coefficient amplitude.
-/

noncomputable section

namespace EulerContinuousPathCalculus

open ContinuousLinearMap EulerContinuousTimeIntegral
open scoped ContDiff

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K,E) := inferInstance
private local instance : NormedSpace ℝ C(K,E) := inferInstance
private local instance : NormedAddCommGroup C(K,F) := inferInstance
private local instance : NormedSpace ℝ C(K,F) := inferInstance
private local instance : NormedAddCommGroup C(K,E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K,E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (C(K,E) →L[ℝ] C(K,F)) := inferInstance
private local instance : NormedSpace ℝ (C(K,E) →L[ℝ] C(K,F)) := inferInstance

/-- The actual coefficient-to-continuous-multiplier map is linear. -/
def coefficientLinear : C(K,E →L[ℝ] F) →ₗ[ℝ] (C(K,E) →L[ℝ] C(K,F)) where
  toFun := multiplier
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro p
    apply ContinuousMap.ext
    intro t
    rfl
  map_smul' r A := by
    apply ContinuousLinearMap.ext
    intro p
    apply ContinuousMap.ext
    intro t
    rfl

/-- A bounded linear map in the actual uniform coefficient norm. -/
def coefficientMap : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) where
  toLinearMap := coefficientLinear
  cont := AddMonoidHomClass.continuous_of_bound (coefficientLinear (K := K) (E := E) (F := F))
    1 (fun A => by
      change ‖multiplier A‖ ≤ (1 : ℝ)*‖A‖
      simpa only [one_mul] using multiplier_norm A)

@[simp] theorem coefficientMap_apply (A : C(K,E →L[ℝ] F)) : coefficientMap A = multiplier A := rfl

/-- Coefficient lifting to continuous paths is a norm contraction. -/
theorem coefficientMap_norm : ‖coefficientMap (K := K) (E := E) (F := F)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  simpa only [coefficientMap_apply, one_mul] using multiplier_norm A

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Genuine parameter regularity of the continuous multiplier. -/
theorem contDiff_multiplier (A : P → C(K,E →L[ℝ] F)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x => multiplier (A x)) := by
  change ContDiff ℝ n ((coefficientMap (K := K) (E := E) (F := F)) ∘ A)
  exact ContDiff.comp (g := coefficientMap (K := K) (E := E) (F := F)) (f := A)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(K,E →L[ℝ] F)) (F := C(K,E) →L[ℝ] C(K,F)) coefficientMap) hA

end EulerContinuousPathCalculus

/-! Smooth bounded fields on a general real normed domain, with actual
spatial jets continuous in the uniform time-path norm. This extends the
ordinary-space coefficient interface to the lifted four-dimensional flow. -/

noncomputable section

open scoped ContDiff BoundedContinuousFunction

universe u

structure SmoothTimeField (K E V : Type u) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : C(K, E →ᵇ V)
  smooth : ∀ t, ContDiff ℝ ∞ (field t : E → V)
  jet : (n : ℕ) → C(K, E →ᵇ (E [×n]→L[ℝ] V))
  jet_eq : ∀ n t x, jet n t x = iteratedFDeriv ℝ n (field t : E → V) x

namespace SmoothTimeField

variable {K E V W : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance : NormedAddCommGroup (E →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup (E →ᵇ W) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ W) := inferInstance
private local instance : NormedAddCommGroup (E →ᵇ (E →L[ℝ] V)) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ (E →L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

def mapPath (L : V →L[ℝ] W) : C(K,E →ᵇ V) →L[ℝ] C(K,E →ᵇ W) :=
  (L.compLeftContinuousBounded E).compLeftContinuous ℝ K

def derivativeField (A : SmoothTimeField K E V) : C(K,E →ᵇ (E →L[ℝ] V)) :=
  mapPath (continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap
    (A.jet 1)

theorem derivativeField_eq (A : SmoothTimeField K E V) (t : K) (x : E) :
    A.derivativeField t x = fderiv ℝ (A.field t : E → V) x := by
  change continuousMultilinearCurryFin1 ℝ E V (A.jet 1 t x) = _
  rw [A.jet_eq]
  apply ContinuousLinearMap.ext
  intro a
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp

def derivativeJet (A : SmoothTimeField K E V) (n : ℕ) :
    C(K,E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) :=
  mapPath (K := K) (V := E [×(n+1)]→L[ℝ] V) (W := E [×n]→L[ℝ] (E →L[ℝ] V))
    (continuousMultilinearCurryRightEquiv' ℝ n E V).toContinuousLinearEquiv.toContinuousLinearMap
    (A.jet (n+1))

theorem derivativeJet_eq (A : SmoothTimeField K E V) (n : ℕ) (t : K) (x : E) :
    A.derivativeJet n t x = iteratedFDeriv ℝ n (fderiv ℝ (A.field t : E → V)) x := by
  change continuousMultilinearCurryRightEquiv' ℝ n E V (A.jet (n+1) t x) = _
  rw [A.jet_eq, iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E V).apply_symm_apply _

def derivative (A : SmoothTimeField K E V) : SmoothTimeField K E (E →L[ℝ] V) where
  field := A.derivativeField
  smooth t := by
    have he : (A.derivativeField t : E → E →L[ℝ] V) = fderiv ℝ (A.field t : E → V) :=
      funext (A.derivativeField_eq t)
    rw [he]
    exact (A.smooth t).fderiv_right (m := ∞) (by simp)
  jet := A.derivativeJet
  jet_eq n t x := by
    have he : (A.derivativeField t : E → E →L[ℝ] V) = fderiv ℝ (A.field t : E → V) :=
      funext (A.derivativeField_eq t)
    rw [he]
    exact A.derivativeJet_eq n t x

end SmoothTimeField

/-!
# Smooth substitution of a continuous path into a smooth coefficient field

The derivative is the actual pointwise derivative multiplier.  A uniform
second-derivative remainder proves Fréchet differentiability in the path
sup norm, and iteration gives smoothness at every order.
-/

noncomputable section


open scoped ContDiff BoundedContinuousFunction Topology

namespace SmoothTimeField

open EulerContinuousTimeIntegral EulerContinuousPathCalculus

variable {K E : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup C(K, E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ C(K, E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

omit [TopologicalSpace K] [CompactSpace K] in
private theorem quadratic_taylor_bound
    (f : E → V) (hf : ContDiff ℝ ∞ f) (M : ℝ) (hM : 0 ≤ M)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x v : E) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hdifference (y : E) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (s := Set.univ) (fun z _ => hdf z) (fun z _ => hD₂ z)
      (convex_univ : Convex ℝ (Set.univ : Set E)) (Set.mem_univ x) (Set.mem_univ y)
  have hbound (y : E) (hy : y ∈ Metric.closedBall x ‖v‖) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖v‖ := by
    exact (hdifference y).trans (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,
      dist_eq_norm] using hy) hM)
  have H := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := f) (s := Metric.closedBall x ‖v‖) (C := M * ‖v‖)
    (φ := fderiv ℝ f x) (x := x) (y := x+v)
    (fun y _ => (hf.differentiable (by simp)) y) hbound (convex_closedBall x ‖v‖)
    (by simp) (by simp [dist_eq_norm])
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using H

def superposition (A : SmoothTimeField K E V) (u : C(K, E)) : C(K,V) where
  toFun t := A.field t (u t)
  continuous_toFun := by fun_prop

@[simp] theorem superposition_apply (A : SmoothTimeField K E V)
    (u : C(K,E)) (t : K) : A.superposition u t = A.field t (u t) := rfl

def superpositionDerivative (A : SmoothTimeField K E V) (u : C(K,E)) :
    C(K,E) →L[ℝ] C(K,V) :=
  EulerContinuousTimeIntegral.multiplier (A.derivative.superposition u)

theorem superpositionDerivative_apply (A : SmoothTimeField K E V)
    (u h : C(K,E)) (t : K) :
    A.superpositionDerivative u h t = fderiv ℝ (A.field t : E → V) (u t) (h t) := by
  change A.derivativeField t (u t) (h t) = _
  rw [A.derivativeField_eq]

theorem superposition_taylor_bound (A : SmoothTimeField K E V)
    (u v : C(K,E)) :
    ‖A.superposition v - A.superposition u - A.superpositionDerivative u (v-u)‖ ≤
      ‖A.jet 2‖ * ‖v-u‖^2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖A.field t (v t) - A.field t (u t) - A.superpositionDerivative u (v-u) t‖ ≤ _
  rw [A.superpositionDerivative_apply]
  have h₂ (x : E) : ‖fderiv ℝ (fderiv ℝ (A.field t : E → V)) x‖ ≤ ‖A.jet 2‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, ← A.jet_eq]
    exact ((A.jet 2 t).norm_coe_le_norm x).trans ((A.jet 2).norm_coe_le_norm t)
  have h := quadratic_taylor_bound
    (A.field t : E → V) (A.smooth t) ‖A.jet 2‖ (norm_nonneg _) h₂ (u t) (v t-u t)
  have he : u t + (v t-u t) = v t := by abel
  rw [he] at h
  have hv : ‖v t-u t‖ ≤ ‖v-u‖ := (v-u).norm_coe_le_norm t
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (norm_nonneg _))

theorem superposition_hasFDerivAt (A : SmoothTimeField K E V) (u : C(K,E)) :
    HasFDerivAt A.superposition (A.superpositionDerivative u) u := by
  apply hasFDerivAt_iff_tendsto.mpr
  apply squeeze_zero
    (fun v => mul_nonneg (inv_nonneg.mpr (norm_nonneg (v-u))) (norm_nonneg _))
    (g := fun v : C(K,E) => ‖A.jet 2‖ * ‖v-u‖)
  · intro v
    calc
      _ ≤ ‖v-u‖⁻¹ * (‖A.jet 2‖ * ‖v-u‖^2) :=
        mul_le_mul_of_nonneg_left (A.superposition_taylor_bound u v)
          (inv_nonneg.mpr (norm_nonneg _))
      _ = _ := by
        by_cases h : ‖v-u‖ = 0
        · simp only [h, inv_zero, zero_mul, mul_zero]
        · field_simp
  · have hc : Continuous (fun v : C(K,E) => ‖A.jet 2‖ * ‖v-u‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto u

theorem superposition_fderiv (A : SmoothTimeField K E V) :
    fderiv ℝ A.superposition = A.superpositionDerivative :=
  funext (fun u => (A.superposition_hasFDerivAt u).fderiv)

private theorem superposition_contDiff_nat (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (A : SmoothTimeField K E V), ContDiff ℝ n A.superposition := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun u => (A.superposition_hasFDerivAt u).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun u => (A.superposition_hasFDerivAt u).differentiableAt, by simp, ?_⟩
    rw [A.superposition_fderiv]
    exact contDiff_multiplier A.derivative.superposition
      (ih (E →L[ℝ] V) A.derivative)

theorem superposition_contDiff (A : SmoothTimeField K E V) :
    ContDiff ℝ ∞ A.superposition :=
  contDiff_infty.mpr (fun n => superposition_contDiff_nat n V A)

end SmoothTimeField

/-! A continuous, already constructed solution of a smooth identity is
smooth when the derivative in its value variable is invertible. The local
inverse theorem proves regularity; no new solution is postulated. -/

noncomputable section

open Filter Function
open scoped Topology ContDiff

namespace EulerSmoothImplicitLift

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffAt_of_identity
    (Y : P → E) (G : E → F) (H : P → F) (x : P) (n : ℕ∞ω)
    (hn : n ≠ 0) (hY : ContinuousAt Y x)
    (hG : ContDiffAt ℝ n G (Y x)) (hH : ContDiffAt ℝ n H x)
    (L : E ≃L[ℝ] F) (hL : HasFDerivAt G (L : E →L[ℝ] F) (Y x))
    (heq : ∀ y, G (Y y) = H y) : ContDiffAt ℝ n Y x := by
  let J := hG.localInverse hL hn
  have hJ : ContDiffAt ℝ n J (H x) := by
    rw [← heq x]
    exact hG.to_localInverse hL hn
  have hleft : ∀ᶠ z in 𝓝 (Y x), J (G z) = z :=
    (hG.hasStrictFDerivAt' hL hn).eventually_left_inverse
  have he : Y =ᶠ[𝓝 x] J ∘ H := by
    filter_upwards [hY.tendsto.eventually hleft] with y hy
    change Y y = J (H y)
    rw [← heq y]
    exact hy.symm
  exact (hJ.comp x hH).congr_of_eventuallyEq he

end EulerSmoothImplicitLift
