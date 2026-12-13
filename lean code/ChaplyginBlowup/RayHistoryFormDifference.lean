import ChaplyginBlowup.RayHistoryH1Form
import ChaplyginBlowup.TimeOperatorH1Bounds

/-! Quantitative differences of the actual history action. Coefficient
variation enters once in each term of the bilinear form difference. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

/-- The actual potential term is a time multiplier on the graph value. -/
theorem historyPotential_norm_le {T C : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (hC : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ C) (u : H1 (E := Space) T) :
    ‖historyPotential hT hH u‖ ≤ C*‖(u : Graph T Space).fst‖ := by
  apply timeOperator_norm_le H hC
  filter_upwards [historyPotential_ae hT hH u,trace_ae_eq hT u] with t hp ht
  rw [hp,ht]

/-- Compare the two actual potential operators on the same H¹ path. -/
theorem historyPotential_sub_norm_le {T D : ℝ} (hT : 0 < T)
    {H K : ℝ → Space →L[ℝ] Space}
    (hH : ContinuousOn H (Icc 0 T)) (hK : ContinuousOn K (Icc 0 T))
    (hD : ∀ t ∈ Icc 0 T, ‖H t-K t‖ ≤ D) (u : H1 (E := Space) T) :
    ‖historyPotential hT hH u-historyPotential hT hK u‖ ≤ D*‖(u : Graph T Space).fst‖ := by
  apply timeOperator_norm_le (fun t => H t-K t) hD
  filter_upwards [historyPotential_ae hT hH u,historyPotential_ae hT hK u,trace_ae_eq hT u,
    Lp.coeFn_sub (historyPotential hT hH u) (historyPotential hT hK u)] with t hp hq ht hsub
  rw [hsub,Pi.sub_apply,hp,hq,ht,sub_apply]

/-- Bound the actual bilinear action in the value and derivative graph norms. -/
theorem historyForm_abs_le {T C : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (hC : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ C) (u v : H1 (E := Space) T) :
    |historyForm hT hH u v| ≤
      ‖(u : Graph T Space).snd‖*‖(v : Graph T Space).snd‖+
        C*‖(u : Graph T Space).fst‖*‖(v : Graph T Space).fst‖ := by
  calc
    _ ≤ |⟪(u : Graph T Space).snd,(v : Graph T Space).snd⟫|+
        |⟪historyPotential hT hH u,(v : Graph T Space).fst⟫| := abs_sub _ _
    _ ≤ ‖(u : Graph T Space).snd‖*‖(v : Graph T Space).snd‖+
        ‖historyPotential hT hH u‖*‖(v : Graph T Space).fst‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (historyPotential_norm_le hT hH hC u) (norm_nonneg _))

/-- With the two paths fixed, only one potential-coefficient difference remains. -/
theorem historyForm_coefficient_difference_le {T D : ℝ} (hT : 0 < T)
    {H K : ℝ → Space →L[ℝ] Space}
    (hH : ContinuousOn H (Icc 0 T)) (hK : ContinuousOn K (Icc 0 T))
    (hD : ∀ t ∈ Icc 0 T, ‖H t-K t‖ ≤ D) (u v : H1 (E := Space) T) :
    |historyForm hT hH u v-historyForm hT hK u v| ≤
      D*‖(u : Graph T Space).fst‖*‖(v : Graph T Space).fst‖ := by
  have he : historyForm hT hH u v-historyForm hT hK u v =
      -⟪historyPotential hT hH u-historyPotential hT hK u,(v : Graph T Space).fst⟫ := by
    simp only [historyForm,inner_sub_left]
    ring
  rw [he,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (historyPotential_sub_norm_le hT hH hK hD u) (norm_nonneg _))

/-- Compare two actual actions. Each term contains exactly one path
difference or one potential difference, as required for label variation. -/
theorem historyForm_sub_le {T C D : ℝ} (hT : 0 < T)
    {H K : ℝ → Space →L[ℝ] Space}
    (hH : ContinuousOn H (Icc 0 T)) (hK : ContinuousOn K (Icc 0 T))
    (hC : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ C)
    (hD : ∀ t ∈ Icc 0 T, ‖H t-K t‖ ≤ D)
    (u v w z : H1 (E := Space) T) :
    |historyForm hT hH u v-historyForm hT hK w z| ≤
      (‖((u-w : H1 (E := Space) T) : Graph T Space).snd‖*‖(v : Graph T Space).snd‖+
        C*‖((u-w : H1 (E := Space) T) : Graph T Space).fst‖*‖(v : Graph T Space).fst‖)+
      (‖(w : Graph T Space).snd‖*‖((v-z : H1 (E := Space) T) : Graph T Space).snd‖+
        C*‖(w : Graph T Space).fst‖*‖((v-z : H1 (E := Space) T) : Graph T Space).fst‖)+
      D*‖(w : Graph T Space).fst‖*‖(z : Graph T Space).fst‖ := by
  have he : historyForm hT hH u v-historyForm hT hK w z =
      historyForm hT hH (u-w) v+historyForm hT hH w (v-z)+
        (historyForm hT hH w z-historyForm hT hK w z) := by
    rw [historyForm_sub_left,historyForm_sub_right]
    ring
  calc
    _ = |historyForm hT hH (u-w) v+historyForm hT hH w (v-z)+
        (historyForm hT hH w z-historyForm hT hK w z)| := congrArg abs he
    _ ≤ (|historyForm hT hH (u-w) v|+|historyForm hT hH w (v-z)|)+
        |historyForm hT hH w z-historyForm hT hK w z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (historyForm_abs_le hT hH hC (u-w) v)
      (historyForm_abs_le hT hH hC w (v-z))) (historyForm_coefficient_difference_le hT hH hK hD w z)

end ChaplyginBlowup.Ray
