import ChaplyginBlowup.AcousticCutoffEnvelopeBudget
import ChaplyginBlowup.SpatialCoefficientTraceContinuity

/-! Uniform time continuity in the spatial supremum norm from the original
radial L¹ envelope. No Sobolev bound for a time derivative is required. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction Topology
namespace ChaplyginBlowup.Acoustic

private theorem exists_bounded_path_of_uniform_tail {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (f : Icc (0:ℝ) T → Space → E) (hf : Continuous (Function.uncurry f))
    (tail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t x, R ≤ ‖x‖ → ‖f t x‖ ≤ ε) :
    ∃ G : Icc (0:ℝ) T → (Space →ᵇ E), Continuous G ∧ ∀ t x, G t x = f t x := by
  let I := Icc (0:ℝ) T
  have balls (r : ℝ) : Continuous (fun p : I × Metric.closedBall (0:Space) r => f p.1 p.2.val) :=
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨R,small⟩ := tail 1 zero_lt_one
  let A : C(I × Metric.closedBall (0:Space) R,E) := ⟨_,balls R⟩
  have bound (t : I) (x : Space) : ‖f t x‖ ≤ max ‖A.curry t‖ 1 := by
    by_cases h : x ∈ Metric.closedBall (0:Space) R
    · exact ((A.curry t).norm_coe_le_norm ⟨x,h⟩).trans (le_max_left _ _)
    · exact (small t x (le_of_lt (by simpa [Metric.mem_closedBall] using h))).trans (le_max_right _ _)
  let G (t : I) := BoundedContinuousFunction.ofNormedAddCommGroup (f t)
    (hf.comp (continuous_const.prodMk continuous_id)) _ (bound t)
  refine ⟨G,continuous_iff_continuousAt.mpr (fun t => ?_),fun _ _ => rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,far⟩ := tail (ε/4) (by positivity)
  let H : C(I × Metric.closedBall (0:Space) r,E) := ⟨_,balls r⟩
  filter_upwards [Metric.tendsto_nhds.mp (H.curry.continuous.tendsto t) (ε/2) (by positivity)] with s near
  change dist (H.curry s) (H.curry t) < ε/2 at near
  change dist (G s) (G t) < ε
  rw [dist_eq_norm] at near ⊢
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε/2)).mpr
  intro x
  change ‖f s x-f t x‖ ≤ ε/2
  by_cases h : x ∈ Metric.closedBall (0:Space) r
  · exact ((H.curry s-H.curry t).norm_coe_le_norm ⟨x,h⟩).trans near.le
  · have outside : r ≤ ‖x‖ := le_of_lt (by simpa [Metric.mem_closedBall] using h)
    exact (norm_sub_le _ _).trans ((add_le_add (far s x outside) (far t x outside)).trans_eq (by ring))

/-- The radial control on the open time interval yields a closed path in the
uniform norm for any jointly continuous physical representative. The
envelope can be singular at the origin. -/
theorem bounded_path_of_interior_radial_envelope {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] (f : Icc (0:ℝ) T → Space → E)
    (hf : Continuous (Function.uncurry f)) {B : ℝ → ℝ}
    (dec : AntitoneOn B (Ioi 0)) (pos : ∀ s > 0, 0 ≤ B s)
    (finite : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≠ ⊤)
    (envelope : ∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T → ∀ x : Space, 0 < ‖x‖ → ‖f t x‖ ≤ B ‖x‖) :
    ∃ F : Icc (0:ℝ) T → (Space →ᵇ E), Continuous F ∧ ∀ t x, F t x = f t x := by
  apply exists_bounded_path_of_uniform_tail f hf
  let M := (eLpNorm B 1 (volume.restrict (Ioi (0:ℝ)))).toReal
  have m0 : 0 ≤ M := ENNReal.toReal_nonneg
  intro ε he
  refine ⟨(M+1)/ε,?_⟩
  intro t x hx
  have r0 : 0 < ‖x‖ := (div_pos (by linarith only [m0]) he).trans_le hx
  let g (s : ℝ) := ‖f (projIcc 0 T hT.le s) x‖
  have proj : Continuous (projIcc 0 T hT.le) := continuous_projIcc
  have cont : Continuous g := (hf.comp (proj.prodMk (continuous_const : Continuous (fun _ : ℝ => x)))).norm
  have inner : Ioo 0 T ⊆ {s | g s ≤ B ‖x‖} := by
    intro s hs
    let u : Icc (0:ℝ) T := ⟨s,Ioo_subset_Icc_self hs⟩
    have eq : projIcc 0 T hT.le s = u := projIcc_of_mem hT.le u.property
    change ‖f (projIcc 0 T hT.le s) x‖ ≤ B ‖x‖
    rw [eq]
    exact envelope u hs x r0
  have closed := closure_minimal inner (isClosed_le cont continuous_const)
  rw [closure_Ioo hT.ne] at closed
  have atTime : ‖f t x‖ ≤ B ‖x‖ := by
    have ht : g t ≤ B ‖x‖ := closed t.property
    simpa only [g,projIcc_val] using ht
  have mass := radial_mul_envelope_le dec pos finite r0
  have budget : M+1 ≤ ‖x‖*ε := (div_le_iff₀ he).mp hx
  apply atTime.trans
  apply (mul_le_mul_iff_right₀ r0).mp
  exact mass.trans ((le_add_of_nonneg_right zero_le_one).trans budget)

end ChaplyginBlowup.Acoustic
