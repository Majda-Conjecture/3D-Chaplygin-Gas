import ChaplyginBlowup.LagrangianMassSpatial
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import ChaplyginBlowup.OpenAIGeometry.SeparatingTimeDerivative

/-! The time derivative of a spatial multiplier follows from the fundamental
theorem of calculus in the uniform spatial norm. This uses continuity of
the first derivative and applies to the actual coefficients along the flow. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Interval Topology BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- Uniform limits of spatial coefficients give operator-norm limits of the
corresponding multiplication operators on the full spatial L² space. -/
def boundedSpatialMultiplier :
    (Space →ᵇ (Space →L[ℝ] Space)) →L[ℝ] (SpatialL2 →L[ℝ] SpatialL2) := by
  let A : (Space →ᵇ (Space →L[ℝ] Space)) →ₗ[ℝ] Lp (Space →L[ℝ] Space) ∞ (volume : Measure Space) :=
    { toFun := fun f => (f.memLp_top (μ := (volume : Measure Space))).toLp (f : Space → Space →L[ℝ] Space)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B := A.mkContinuous 1 (fun (f : Space →ᵇ (Space →L[ℝ] Space)) => by
    rw [one_mul]
    change ‖(f.memLp_top (μ := (volume : Measure Space))).toLp (f : Space → Space →L[ℝ] Space)‖ ≤ ‖f‖
    rw [Lp.norm_toLp,eLpNorm_exponent_top]
    calc
      _ ≤ (ENNReal.ofReal ‖f‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.norm_coe_le_norm))
      _ = ‖f‖ := ENNReal.toReal_ofReal (norm_nonneg f))
  exact (operatorFieldOnL2 (volume : Measure Space)).comp B

theorem boundedSpatialMultiplier_ae (f : Space →ᵇ (Space →L[ℝ] Space)) (u : SpatialL2) :
    ∀ᵐ x ∂(volume : Measure Space), boundedSpatialMultiplier f u x = f x (u x) := by
  let hf := f.memLp_top (μ := (volume : Measure Space))
  filter_upwards [operatorFieldOnL2_ae (volume : Measure Space) (hf.toLp _) u,hf.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (fun M : Space →L[ℝ] Space => M (u x)) hy)

theorem boundedSpatialMultiplier_mul (A B : Space →ᵇ (Space →L[ℝ] Space)) :
    boundedSpatialMultiplier (A*B) = boundedSpatialMultiplier A*boundedSpatialMultiplier B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedSpatialMultiplier_ae (A*B) u,boundedSpatialMultiplier_ae A (boundedSpatialMultiplier B u),
    boundedSpatialMultiplier_ae B u] with x hab ha hb
  change boundedSpatialMultiplier (A*B) u x = boundedSpatialMultiplier A (boundedSpatialMultiplier B u) x
  rw [hab,ha,hb]
  rfl

theorem boundedSpatialMultiplier_one : boundedSpatialMultiplier 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  exact boundedSpatialMultiplier_ae 1 u

/-- Point evaluations separate bounded continuous fields. The closed-slab
time derivative follows from the project's separating-observations lemma. -/
theorem hasDerivAt_boundedSpatialPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (f : SpaceTime → E) (A D : Icc (0:ℝ) T → (Space →ᵇ E))
    (hA : Continuous A) (hD : Continuous D) (hRep : ∀ t x, A t x = f (t,x))
    (hd : ∀ t : Icc (0:ℝ) T, ∀ x, HasDerivAt (fun s => f (s,x)) (D t x) (t:ℝ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => A (projIcc 0 T hT s)) (D ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  let U : Trace T (Space →ᵇ E) := ⟨A,hA⟩
  let V : Trace T (Space →ᵇ E) := ⟨D,hD⟩
  let ev (x : Space) : (Space →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM (β := E) ℝ x
  have sep : Function.Injective (fun u : Space →ᵇ E => fun x => ev x u) := by
    intro u v huv
    apply BoundedContinuousFunction.ext
    exact fun x => congrFun huv x
  have obs (x : Space) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => ev x (traceExtension hT U r)) (ev x (V ⟨s,hs.1.le,hs.2.le⟩)) s := by
    apply (hd ⟨s,Ioo_subset_Icc_self hs⟩ x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    change A (projIcc 0 T hT r) x = f (r,x)
    rw [projIcc_of_mem hT (Ioo_subset_Icc_self hr),hRep]
  exact (hasDerivWithinAt_trace_of_separating_observations hT U V ev sep obs
    ⟨t,Ioo_subset_Icc_self ht⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Pointwise motion with uniformly bounded speed gives a continuous
curve in the uniform spatial norm, including both endpoints. -/
theorem exists_boundedSpatialPath_of_timeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (f d : SpaceTime → E) {M K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ t : Icc (0:ℝ) T, Continuous (fun x => f (t,x)))
    (hM : ∀ t : Icc (0:ℝ) T, ∀ x, ‖f (t,x)‖ ≤ M)
    (hd : ∀ t : Icc (0:ℝ) T, ∀ x, HasDerivAt (fun s => f (s,x)) (d (t,x)) (t:ℝ))
    (hBound : ∀ t : Icc (0:ℝ) T, ∀ x, ‖d (t,x)‖ ≤ K) :
    ∃ A : Icc (0:ℝ) T → Space →ᵇ E, Continuous A ∧ ∀ t x, A t x = f (t,x) := by
  let A (t : Icc (0:ℝ) T) := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (t,x)) (hf t) M (hM t)
  refine ⟨A,?_,fun _ _ => rfl⟩
  have hLip : LipschitzWith ⟨K,hK⟩ A := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply (BoundedContinuousFunction.dist_le (mul_nonneg hK dist_nonneg)).2
    intro x
    have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => f (u,x)) (f' := fun u => d (u,x))
      (fun u hu => (hd ⟨u,hu⟩ x).hasDerivWithinAt) (fun u hu => hBound ⟨u,hu⟩ x)
      t.property s.property
    change dist (f (s,x)) (f (t,x)) ≤ K*dist (s:ℝ) (t:ℝ)
    simpa only [dist_eq_norm] using h
  exact hLip.continuous

/-- Composition with a moving flow preserves uniform spatial continuity in time
when the physical coefficient and its first spatial derivative have bounded,
continuous traces. -/
theorem exists_boundedSpatialPullback_of_firstWords {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    (f : Icc (0:ℝ) T → Space → E) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hWords : HasContinuousBoundedSpatialDerivativesTo 1 f)
    (X : Icc (0:ℝ) T → C(Space,Space)) {M : ℝ≥0}
    (hMotion : ∀ x, LipschitzWith M (fun t => X t x)) :
    ∃ A : Icc (0:ℝ) T → Space →ᵇ E, Continuous A ∧ ∀ t x, A t x = f t (X t x) := by
  let I := Icc (0:ℝ) T
  obtain ⟨F,hF,hFre⟩ := hWords [] (by simp)
  have hRe (t : I) : (F t : Space → E) = f t := funext (hFre t)
  have hdWords : HasContinuousBoundedSpatialDerivativesTo 0 (fun t => fderiv ℝ (f t)) :=
    hWords.fderiv hf
  obtain ⟨D,hD,hDer⟩ := hdWords [] (by simp)
  obtain ⟨k,hk⟩ := (isCompact_range hD.norm).bddAbove
  let K : ℝ≥0 := ⟨max k 0,le_max_right _ _⟩
  have hLip (t : I) : LipschitzWith K (F t : Space → E) := by
    rw [hRe]
    apply lipschitzWith_of_nnnorm_fderiv_le ((hf t).differentiable (by simp))
    intro x
    change ‖fderiv ℝ (f t) x‖ ≤ (K:ℝ)
    calc
      _ = ‖D t x‖ := congrArg norm (hDer t x).symm
      _ ≤ ‖D t‖ := (D t).norm_coe_le_norm x
      _ ≤ (K:ℝ) := (hk ⟨t,rfl⟩).trans (le_max_left _ _)
  let A (t : I) := (F t).compContinuous (X t)
  refine ⟨A,?_,fun t x => hFre t (X t x)⟩
  apply continuous_iff_continuousAt.2
  intro s
  let H (t : I) := dist (F t) (F s) + (K:ℝ)*(M:ℝ)*dist t s
  have hH : Continuous H := (hF.dist continuous_const).add (continuous_const.mul (continuous_id.dist continuous_const))
  have hHs : H s = 0 := by simp [H]
  have hlim := hH.tendsto s
  rw [hHs] at hlim
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) hlim
  apply (BoundedContinuousFunction.dist_le (show 0 ≤ H t from add_nonneg dist_nonneg
    (mul_nonneg (mul_nonneg K.coe_nonneg M.coe_nonneg) dist_nonneg))).2
  intro x
  calc
    dist (A t x) (A s x) ≤ dist (F t (X t x)) (F s (X t x))+
        dist (F s (X t x)) (F s (X s x)) := dist_triangle _ _ _
    _ ≤ dist (F t) (F s)+(K:ℝ)*((M:ℝ)*dist t s) :=
      add_le_add (BoundedContinuousFunction.dist_coe_le_dist (X t x))
        (((hLip s).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ((hMotion x).dist_le_mul t s) K.coe_nonneg))
    _ = H t := by simp only [H,mul_assoc]

end ChaplyginBlowup.Acoustic
