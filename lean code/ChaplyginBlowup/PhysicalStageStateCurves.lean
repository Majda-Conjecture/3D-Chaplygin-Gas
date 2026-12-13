import ChaplyginBlowup.WeightedClosedSlabCurve
import ChaplyginBlowup.SoundEulerRepresentation

/-! The weighted zeroth-order bound on a finite physical layer supplies the
two closed-time paths used when summing the radial increments. -/

noncomputable section
open Set Filter
open scoped Topology ZeroAtInfty
namespace ChaplyginBlowup.Acoustic

/-- Joint continuity and uniform spatial decay suffice for continuity of
the slices in the supremum norm, including both time endpoints. -/
theorem exists_closedSlabCurve_of_weighted_bound {E : Type*} [NormedAddCommGroup E]
    {T a R M : ℝ} (ha : 0 < a) (hR : 0 < R) (f : SpaceTime → E)
    (hf : ContinuousOn f (Icc 0 T ×ˢ (univ : Set Space)))
    (hWeight : ∀ t ∈ Icc 0 T, ∀ x, conjugatingWeight a R x*‖f (t,x)‖ ≤ M) :
    ∃ V : C(Icc (0:ℝ) T,C₀(Space,E)), ∀ t x, V t x = f (t,x) := by
  let g (x : Space) := M*(conjugatingWeight a R x)⁻¹
  have hDecay : Tendsto g (cocompact Space) (𝓝 0) := by
    simpa only [g,mul_zero] using (conjugatingWeight_inverse_tendsto_zero ha hR).const_mul M
  have hBound (t : Icc (0:ℝ) T) (x : Space) : ‖f (t,x)‖ ≤ g x := by
    change ‖f (t,x)‖ ≤ M*(conjugatingWeight a R x)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (conjugatingWeight_pos a R x),mul_comm]
    exact hWeight t t.property x
  let V (t : Icc (0:ℝ) T) : C₀(Space,E) :=
    { toFun := fun x => f (t,x)
      continuous_toFun := continuousOn_univ.mp
        (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨t.property,mem_univ _⟩))
      zero_at_infty' := squeeze_zero_norm (hBound t) hDecay }
  refine ⟨⟨V,?_⟩,fun _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨K,hK,hOutside⟩ := Filter.mem_cocompact.1 (hDecay.eventually_lt_const (by linarith : 0 < ε/4))
  have hUC := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
    (hf.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun s hs => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
  intro x
  change dist (f (s,x)) (f (t,x)) ≤ ε/2
  by_cases hx : x ∈ K
  · change dist (s:ℝ) (t:ℝ) < δ at hs
    have h : dist ((s:ℝ),x) ((t:ℝ),x) < δ := by
      simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hs
    exact (hMod _ ⟨s.property,hx⟩ _ ⟨t.property,hx⟩ h).le
  · have hg : g x < ε/4 := hOutside hx
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hBound s x,hBound t x,hg])

/-- Both paths are traces of the very solution to which the weighted
bound and the Euler equations apply. -/
theorem exists_state_curves_of_weighted_stage {u : Flow} {T S a R M : ℝ} (hu : SolvesOn u S)
    (hTS : T < S) (ha : 0 < a) (hR : 0 < R)
    (hBound : ∀ t ∈ Icc 0 T, ∀ x, conjugatingWeight a R x*(‖u.v t x‖+‖(u.ρ t x)⁻¹-1‖) ≤ M) :
    ∃ (V : C(Icc (0:ℝ) T,C₀(Space,Space))) (C : C(Icc (0:ℝ) T,C₀(Space,ℝ))),
      (∀ t x, V t x = u.v t x) ∧ ∀ t x, C t x = (u.ρ t x)⁻¹-1 := by
  have hDomain : (Icc 0 T ×ˢ (univ : Set Space)) ⊆ Ico 0 S ×ˢ univ :=
    fun _ h => ⟨⟨h.1.1,h.1.2.trans_lt hTS⟩,h.2⟩
  have hZ := (flowSoundField_contDiffOn hu).continuousOn.mono hDomain
  obtain ⟨V,hV⟩ := exists_closedSlabCurve_of_weighted_bound ha hR
    (fun z => u.v z.1 z.2) (hu.smoothV.continuousOn.mono hDomain)
    (fun t ht x => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (conjugatingWeight_pos a R x).le).trans (hBound t ht x))
  obtain ⟨C,hC⟩ := exists_closedSlabCurve_of_weighted_bound ha hR
    (fun z => (u.ρ z.1 z.2)⁻¹-1) ((WithLp.fstL 2 ℝ ℝ Space).continuous.comp_continuousOn hZ)
    (fun t ht x => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
      (conjugatingWeight_pos a R x).le).trans (hBound t ht x))
  exact ⟨V,C,hV,hC⟩

end ChaplyginBlowup.Acoustic
