import ChaplyginBlowup.AcousticTimeSubinterval
import ChaplyginBlowup.TimeL2Append
import ChaplyginBlowup.TimePrimitiveGraph

/-! Bochner graphs on adjacent intervals, with the actual traces retained. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem intervalIntegral_eq_of_ae_timeMeasure {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) {u v : ℝ → E} (h : u =ᵐ[timeMeasure T] v) :
    (∫ t in a..b, u t) = ∫ t in a..b, v t := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl) h)

set_option maxHeartbeats 3200000 in
private theorem mem_H1_of_trace_eq_initial_add_integral {T : ℝ} (hT : 0 < T)
    (Z : Trace T E) (g : TimeL2 T E) (z : E)
    (hZ : ∀ t : Icc (0:ℝ) T, Z t = z + ∫ s in 0..(t:ℝ), g s) :
    WithLp.toLp 2 (traceToLp hT.le Z,g) ∈ H1 (E := E) T := by
  let c : smoothPaths E := ⟨fun _ => z, by
    change ContDiff ℝ (∞ : ℕ∞ω) (fun _ : ℝ => z)
    exact contDiff_const⟩
  let C := smoothGraph T c
  let P := primitiveGraph hT.le g
  have hC : C ∈ H1 (E := E) T := Submodule.le_topologicalClosure _ ⟨c,rfl⟩
  have hP : P ∈ H1 (E := E) T := primitiveGraph_mem_H1 hT g
  have hFst : traceToLp hT.le Z = C.fst+P.fst := by
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le Z,smoothGraph_fst_ae T c,
      traceToLp_ae hT.le (primitiveTrace hT.le g),Lp.coeFn_add C.fst P.fst] with t ht hc hp hs
    change traceToLp hT.le Z t = Z (projIcc 0 T hT.le t) at ht
    change C.fst t = z at hc
    change P.fst t = primitiveTrace hT.le g (projIcc 0 T hT.le t) at hp
    change (C.fst+P.fst) t = C.fst t+P.fst t at hs
    rw [ht,hs,hc,hp,hZ,primitiveTrace_apply]
  have hCSnd : C.snd = 0 := by
    apply Lp.ext
    filter_upwards [smoothGraph_snd_ae T c,Lp.coeFn_zero (E := E) (p := 2) (μ := timeMeasure T)]
      with t ht hz
    change C.snd t = deriv (fun _ : ℝ => z) t at ht
    rw [ht,hz]
    exact deriv_const t z
  have hGraph : WithLp.toLp 2 (traceToLp hT.le Z,g) = C+P := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact hFst
    · change g = C.snd+g
      rw [hCSnd,zero_add]
  rw [hGraph]
  exact (H1 T).add_mem hC hP

set_option maxHeartbeats 4400000 in
/-- Matching continuous traces across an interior cut produce an `H¹`
graph with the actual concatenated weak derivative. -/
theorem exists_H1_append_of_trace_restrictions {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (X : H1 (E := E) b) (Y : H1 (E := E) d) (Z : Trace (b+d) E)
    (hX : ∀ t : Icc (0:ℝ) b, Z (slabTimeEmbedding (a := 0) le_rfl
      (show 0+b ≤ b+d by rw [zero_add]; exact le_add_of_nonneg_right hd.le) t) = trace hb X t)
    (hY : ∀ s : Icc (0:ℝ) d, Z (slabTimeEmbedding hb.le le_rfl s) = trace hd Y s) :
    ∃ (g : TimeL2 (b+d) E),
      WithLp.toLp 2 (traceToLp (add_nonneg hb.le hd.le) Z,g) ∈ H1 (E := E) (b+d) ∧
      ((g : ℝ → E) =ᵐ[timeMeasure b] ((X : Graph b E).snd : ℝ → E)) ∧
      ((fun s : ℝ => g (b+s)) =ᵐ[timeMeasure d] ((Y : Graph d E).snd : ℝ → E)) := by
  obtain ⟨g,hgX,hgY⟩ := exists_timeL2_append hb.le hd.le (X : Graph b E).snd (Y : Graph d E).snd
  refine ⟨g,?_,hgX,hgY⟩
  let I := Icc (0:ℝ) (b+d)
  let jX := slabTimeEmbedding (a := 0) le_rfl
    (show 0+b ≤ b+d by rw [zero_add]; exact le_add_of_nonneg_right hd.le)
  let jY := slabTimeEmbedding hb.le (show b+d ≤ b+d from le_rfl)
  let t₀ : I := leftEndpoint (add_nonneg hb.le hd.le)
  let t₁ : I := jX (rightEndpoint hb.le)
  have hZero : jX (leftEndpoint hb.le) = t₀ := Subtype.ext (by simp [jX,slabTimeEmbedding,t₀,leftEndpoint])
  have hCut : jY (leftEndpoint hd.le) = t₁ := Subtype.ext (by
    simp [jX,jY,slabTimeEmbedding,t₁,leftEndpoint,rightEndpoint])
  have hLeft (t : Icc (0:ℝ) b) : Z (jX t) = Z t₀+∫ s in 0..(t:ℝ), g s := by
    have hBase := trace_sub_eq_integral hb X (leftEndpoint hb.le) t t.property.1
    have hInt := intervalIntegral_eq_of_ae_timeMeasure le_rfl t.property.1 t.property.2 hgX
    have hStart := hX (leftEndpoint hb.le)
    change Z (jX (leftEndpoint hb.le)) = _ at hStart
    rw [hZero] at hStart
    rw [show Z (jX t) = trace hb X t from hX t,hStart,hInt]
    exact ((sub_eq_iff_eq_add.mp hBase).trans (add_comm _ _))
  have hRight (s : Icc (0:ℝ) d) : Z (jY s) = Z t₁+∫ t in b..b+(s:ℝ), g t := by
    have hBase := trace_sub_eq_integral hd Y (leftEndpoint hd.le) s s.property.1
    have hInt := intervalIntegral_eq_of_ae_timeMeasure le_rfl s.property.1 s.property.2 hgY
    rw [intervalIntegral.integral_comp_add_left,add_zero] at hInt
    have hStart := hY (leftEndpoint hd.le)
    change Z (jY (leftEndpoint hd.le)) = _ at hStart
    rw [hCut] at hStart
    rw [show Z (jY s) = trace hd Y s from hY s,hStart,hInt]
    exact ((sub_eq_iff_eq_add.mp hBase).trans (add_comm _ _))
  have hIntegrable {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ b+d) :
      IntervalIntegrable (g : ℝ → E) volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr
      (((Lp.memLp g).integrable (by norm_num)).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc ha ht) le_rfl))
  apply mem_H1_of_trace_eq_initial_add_integral (add_pos hb hd) Z g (Z t₀)
  intro t
  by_cases ht : (t:ℝ) ≤ b
  · let s : Icc (0:ℝ) b := ⟨t,t.property.1,ht⟩
    have hs : jX s = t := Subtype.ext (zero_add _)
    simpa only [hs] using hLeft s
  · have hbt : b ≤ (t:ℝ) := le_of_not_ge ht
    let s : Icc (0:ℝ) d := ⟨(t:ℝ)-b,sub_nonneg.mpr hbt,sub_le_iff_le_add.mpr (by linarith [t.property.2])⟩
    have he : b+(s:ℝ) = (t:ℝ) := by dsimp [s]; ring
    have hs : jY s = t := Subtype.ext he
    have hSol : Z t = Z t₁+∫ r in b..(t:ℝ), g r := by simpa only [hs,he] using hRight s
    rw [hSol,hLeft (rightEndpoint hb.le)]
    change (Z t₀ + (∫ r in 0..b, g r))+(∫ r in b..(t:ℝ), g r) = _
    rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals
      (hIntegrable le_rfl hb.le (le_add_of_nonneg_right hd.le)) (hIntegrable hb.le hbt t.property.2)]

end ChaplyginBlowup.TimeSobolev
