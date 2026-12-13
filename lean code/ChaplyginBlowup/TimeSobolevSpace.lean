import ChaplyginBlowup.TimePoincareSmooth
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space

/-! The Sobolev graph space on a finite interval is defined using the time derivative.
The subspace with zero traces at both endpoints is the closure in the graph norm of smooth functions compactly supported in the interior. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions ENNReal Interval RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

abbrev TimeL2 (T : ℝ) (E : Type*) [NormedAddCommGroup E] := Lp E 2 (timeMeasure T)

abbrev Graph (T : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  WithLp 2 (TimeL2 T E × TimeL2 T E)

def timeInterior (T : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem memLp_of_continuousOn {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (timeMeasure T) := by
  have hfc : ContinuousOn f (Ioc 0 T) := hf.mono Ioc_subset_Icc_self
  have hm : AEStronglyMeasurable f (timeMeasure T) :=
    hfc.aestronglyMeasurable measurableSet_Ioc
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound hm C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

def smoothPaths (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (ℝ → E) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := show ContDiff ℝ ∞ (0 : ℝ → E) from contDiff_const
  add_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.add hg
  smul_mem' := fun c f (hf : ContDiff ℝ ∞ f) => hf.const_smul c

theorem smoothPaths_contDiff (f : smoothPaths E) : ContDiff ℝ ∞ (f : ℝ → E) := f.property

theorem smoothPaths_contDiff_one (f : smoothPaths E) : ContDiff ℝ 1 (f : ℝ → E) :=
  (smoothPaths_contDiff f).of_le (by simp)

theorem smoothPaths_differentiable (f : smoothPaths E) : Differentiable ℝ (f : ℝ → E) :=
  (smoothPaths_contDiff_one f).differentiable (by norm_num)

theorem smoothPath_memLp (T : ℝ) (f : smoothPaths E) :
    MemLp (f : ℝ → E) 2 (timeMeasure T) :=
  memLp_of_continuousOn (smoothPaths_contDiff f).continuous.continuousOn

theorem smoothDeriv_memLp (T : ℝ) (f : smoothPaths E) :
    MemLp (deriv (f : ℝ → E)) 2 (timeMeasure T) :=
  memLp_of_continuousOn (smoothPaths_contDiff_one f).continuous_deriv_one.continuousOn

def smoothGraph (T : ℝ) : smoothPaths E →ₗ[ℝ] Graph T E where
  toFun f := WithLp.toLp 2 ((smoothPath_memLp T f).toLp f, (smoothDeriv_memLp T f).toLp (deriv f))
  map_add' f g := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact MemLp.toLp_add (smoothPath_memLp T f) (smoothPath_memLp T g)
    · have he : deriv (↑(f+g) : ℝ → E) = deriv f + deriv g := by
        funext t
        exact deriv_add (smoothPaths_differentiable f t) (smoothPaths_differentiable g t)
      exact (MemLp.toLp_congr (smoothDeriv_memLp T (f+g))
        ((smoothDeriv_memLp T f).add (smoothDeriv_memLp T g)) (EventuallyEq.of_eq he)).trans
        (MemLp.toLp_add (smoothDeriv_memLp T f) (smoothDeriv_memLp T g))
  map_smul' c f := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact MemLp.toLp_const_smul c (smoothPath_memLp T f)
    · have he : deriv (↑(c • f) : ℝ → E) = c • deriv f := by
        funext t
        exact deriv_const_smul c (smoothPaths_differentiable f t)
      exact (MemLp.toLp_congr (smoothDeriv_memLp T (c • f))
        ((smoothDeriv_memLp T f).const_smul c) (EventuallyEq.of_eq he)).trans
        (MemLp.toLp_const_smul c (smoothDeriv_memLp T f))

theorem smoothGraph_fst_ae (T : ℝ) (f : smoothPaths E) :
    ((smoothGraph T f).fst : ℝ → E) =ᵐ[timeMeasure T] f :=
  MemLp.coeFn_toLp (smoothPath_memLp T f)

theorem smoothGraph_snd_ae (T : ℝ) (f : smoothPaths E) :
    ((smoothGraph T f).snd : ℝ → E) =ᵐ[timeMeasure T] deriv f :=
  MemLp.coeFn_toLp (smoothDeriv_memLp T f)

def testPath (T : ℝ) : 𝓓(timeInterior T, E) →ₗ[ℝ] smoothPaths E where
  toFun f := ⟨f, f.contDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def testGraph (T : ℝ) : 𝓓(timeInterior T, E) →ₗ[ℝ] Graph T E :=
  (smoothGraph T).comp (testPath T)

/-- Graph closure of the time derivatives of smooth paths on the closed interval. -/
def H1 (T : ℝ) : Submodule ℝ (Graph T E) :=
  (smoothGraph T).range.topologicalClosure

/-- The standard graph-norm closure of smooth compactly supported paths in `(0,T)`. -/
def H10 (T : ℝ) : Submodule ℝ (Graph T E) :=
  (testGraph T).range.topologicalClosure

theorem H10_le_H1 (T : ℝ) : H10 (E := E) T ≤ H1 T := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨f,rfl⟩
  exact ⟨testPath T f, rfl⟩

instance [CompleteSpace E] (T : ℝ) : CompleteSpace (H1 (E := E) T) := by
  unfold H1
  infer_instance

instance [CompleteSpace E] (T : ℝ) : CompleteSpace (H10 (E := E) T) := by
  unfold H10
  infer_instance

theorem testPath_interior_support {T : ℝ} (hT : 0 < T) (f : 𝓓(timeInterior T, E)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ t, t ≤ a ∨ b ≤ t → f t = 0 := by
  by_cases hne : (tsupport (f : ℝ → E)).Nonempty
  · obtain ⟨a,ha,hmin⟩ := f.hasCompactSupport.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨b,hb,hmax⟩ := f.hasCompactSupport.exists_isMaxOn hne continuous_id.continuousOn
    have ha' : a ∈ Ioo 0 T := f.tsupport_subset ha
    have hb' : b ∈ Ioo 0 T := f.tsupport_subset hb
    have hab : a ≤ b := hmin hb
    refine ⟨a/2,(b+T)/2,by linarith [ha'.1],by linarith [hb'.2],
      by linarith [hb'.2],?_⟩
    intro t ht
    by_contra hft
    have hts : t ∈ tsupport (f : ℝ → E) := subset_closure (show t ∈ Function.support f from hft)
    rcases ht with ht | ht
    · have hc : a ≤ t := hmin hts
      linarith [ha'.1]
    · have hc : t ≤ b := hmax hts
      linarith [hb'.2]
  · refine ⟨T/3,2*T/3,by linarith,by linarith,by linarith,?_⟩
    intro t _
    by_contra hft
    exact hne ⟨t,subset_closure (show t ∈ Function.support f from hft)⟩

end Normed

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem timeL2_norm_sq {T : ℝ} (hT : 0 ≤ T) (u : TimeL2 T E) :
    ‖u‖^2 = ∫ t in 0..T, ‖u t‖^2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hT]
  simp only [real_inner_self_eq_norm_sq]

theorem timeL2_norm_sq_of_ae {T : ℝ} (hT : 0 ≤ T) {u : TimeL2 T E} {f : ℝ → E}
    (he : (u : ℝ → E) =ᵐ[timeMeasure T] f) :
    ‖u‖^2 = ∫ t in 0..T, ‖f t‖^2 := by
  rw [timeL2_norm_sq hT u, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact integral_congr_ae (he.mono fun t e => congrArg (fun x : E => ‖x‖^2) e)

theorem testGraph_poincare {T : ℝ} (hT : 0 < T) (f : 𝓓(timeInterior T, E)) :
    ‖(testGraph T f).fst‖ ≤ (T/Real.pi) * ‖(testGraph T f).snd‖ := by
  have hC : 0 ≤ T/Real.pi := div_nonneg hT.le Real.pi_pos.le
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  change ‖(smoothGraph T (testPath T f)).fst‖^2 ≤ ((T/Real.pi) *
    ‖(smoothGraph T (testPath T f)).snd‖)^2
  rw [mul_pow, timeL2_norm_sq_of_ae hT.le (smoothGraph_fst_ae T (testPath T f)),
    timeL2_norm_sq_of_ae hT.le (smoothGraph_snd_ae T (testPath T f))]
  obtain ⟨a,b,ha,hab,hb,hzero⟩ := testPath_interior_support hT f
  exact time_poincare_smooth_supported ha hab hb (smoothPaths_contDiff_one (testPath T f)) hzero

/-- The exact two-endpoint constant on the complete graph Sobolev space. -/
theorem H10_poincare {T : ℝ} (hT : 0 < T) {w : Graph T E} (hw : w ∈ H10 T) :
    ‖w.fst‖ ≤ (T/Real.pi) * ‖w.snd‖ := by
  have hfst : Continuous (fun v : Graph T E => v.fst) := WithLp.continuous_fst 2 _ _
  have hsnd : Continuous (fun v : Graph T E => v.snd) := WithLp.continuous_snd 2 _ _
  have hclosed : IsClosed {v : Graph T E | ‖v.fst‖ ≤ (T/Real.pi)*‖v.snd‖} :=
    isClosed_le hfst.norm (continuous_const.mul hsnd.norm)
  have hcore : ((testGraph T : 𝓓(timeInterior T, E) →ₗ[ℝ] Graph T E).range :
      Set (Graph T E)) ⊆ {v | ‖v.fst‖ ≤ (T/Real.pi)*‖v.snd‖} := by
    rintro _ ⟨f,rfl⟩
    exact testGraph_poincare hT f
  exact closure_minimal hcore hclosed hw

end Hilbert

end ChaplyginBlowup.TimeSobolev
