import ChaplyginBlowup.L2BochnerFubini
import ChaplyginBlowup.SpacetimeRepresentative
import ChaplyginBlowup.TimeSobolevSpace
import ChaplyginBlowup.L2OperatorField

/-! The isometric identification of joint and iterated (L²) on the slab. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

abbrev SlabFields (T : ℝ) := Lp Space 2 ((timeMeasure T).prod (volume : Measure Space))

private abbrev SpaceFields := Lp Space 2 (volume : Measure Space)

private def slabSlicesToLp {T : ℝ} (f : SlabFields T) : TimeL2 T SpaceFields :=
  (l2Slice_energy (Lp.memLp f)).1.toLp (l2Slice volume (f : ℝ × Space → Space))

private theorem slabSlicesToLp_ae {T : ℝ} (f : SlabFields T) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), slabSlicesToLp f t x = f (t, x) := by
  have ht := (l2Slice_energy (Lp.memLp f)).1.coeFn_toLp
  change (slabSlicesToLp f : ℝ → SpaceFields) =ᵐ[timeMeasure T] l2Slice volume f at ht
  filter_upwards [ht, l2Slice_ae (Lp.memLp f)] with t ht htf
  exact ht ▸ htf

private theorem eq_of_ae_ae {T : ℝ} {u v : TimeL2 T SpaceFields}
    (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), u t x = v t x) : u = v :=
  Lp.ext (h.mono fun _ he => Lp.ext he)

private theorem norm_L2_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private def slabSlicesLinear {T : ℝ} : SlabFields T →ₗᵢ[ℝ] TimeL2 T SpaceFields where
  toFun := slabSlicesToLp
  map_add' f g := by
    change slabSlicesToLp (f + g) = slabSlicesToLp f + slabSlicesToLp g
    apply eq_of_ae_ae
    filter_upwards [slabSlicesToLp_ae (f + g), slabSlicesToLp_ae f, slabSlicesToLp_ae g,
      Lp.coeFn_add (slabSlicesToLp f) (slabSlicesToLp g),
      Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add f g)] with t hfg hf hg hsum hsum'
    change (slabSlicesToLp f + slabSlicesToLp g) t = slabSlicesToLp f t + slabSlicesToLp g t at hsum
    rw [hsum]
    filter_upwards [hfg, hf, hg, hsum', Lp.coeFn_add (slabSlicesToLp f t) (slabSlicesToLp g t)]
      with x hfgx hfx hgx hsumx hx
    change (f + g) (t, x) = f (t, x) + g (t, x) at hsumx
    change (slabSlicesToLp f t + slabSlicesToLp g t) x =
      slabSlicesToLp f t x + slabSlicesToLp g t x at hx
    rw [hfgx, hsumx, hx, hfx, hgx]
  map_smul' k f := by
    change slabSlicesToLp (k • f) = k • slabSlicesToLp f
    apply eq_of_ae_ae
    filter_upwards [slabSlicesToLp_ae (k • f), slabSlicesToLp_ae f,
      Lp.coeFn_smul k (slabSlicesToLp f), Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul k f)]
      with t hkf hf hscale hscale'
    change (k • slabSlicesToLp f) t = k • slabSlicesToLp f t at hscale
    rw [hscale]
    filter_upwards [hkf, hf, hscale', Lp.coeFn_smul k (slabSlicesToLp f t)] with x hkfx hfx hscalex hx
    change (k • f) (t, x) = k • f (t, x) at hscalex
    change (k • slabSlicesToLp f t) x = k • slabSlicesToLp f t x at hx
    rw [hkfx, hscalex, hx, hfx]
  norm_map' f := by
    change ‖slabSlicesToLp f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_L2_sq (slabSlicesToLp f), norm_L2_sq f]
    calc
      _ = ∫ t, ‖l2Slice volume (f : ℝ × Space → Space) t‖ ^ 2 ∂timeMeasure T :=
        integral_congr_ae ((l2Slice_energy (Lp.memLp f)).1.coeFn_toLp.mono
          fun t ht => congrArg (fun a : SpaceFields => ‖a‖ ^ 2) ht)
      _ = _ := (l2Slice_energy (Lp.memLp f)).2

private theorem slabSlicesLinear_surjective (T : ℝ) :
    Function.Surjective (slabSlicesLinear (T := T)) := by
  intro u
  obtain ⟨U, hU, hSlice⟩ := Dyadic.exists_vector_representative (timeMeasure T) (Lp.memLp u).1
  have hI (t : ℝ) : Integrable (fun x : Space => ‖u t x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (u t)).1).mp (Lp.memLp (u t))
  have hIu : Integrable (fun t => ‖u t‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)
  have hm : AEStronglyMeasurable (fun z => ‖U z‖ ^ 2) ((timeMeasure T).prod (volume : Measure Space)) :=
    (continuous_pow 2).comp_aestronglyMeasurable (hU.aestronglyMeasurable.norm)
  have hUlp : MemLp U 2 ((timeMeasure T).prod (volume : Measure Space)) := by
    apply (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr
    refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
    · filter_upwards [hSlice] with t ht
      exact (hI t).congr (ht.symm.mono fun x hx => congrArg (fun y : Space => ‖y‖ ^ 2) hx)
    · apply hIu.congr
      filter_upwards [hSlice] with t ht
      rw [norm_L2_sq]
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      change U (t, x) = u t x at hx
      rw [hx, Real.norm_of_nonneg (sq_nonneg _)]
  let f := hUlp.toLp U
  refine ⟨f, eq_of_ae_ae ?_⟩
  have h := Measure.ae_ae_eq_curry_of_prod hUlp.coeFn_toLp
  filter_upwards [slabSlicesToLp_ae f, hSlice, h] with t hs ht hf
  filter_upwards [hs, ht, hf] with x hsx htx hfx
  exact hsx.trans (hfx.trans htx)

/-- Actual spatial slices identify these two Hilbert spaces isometrically. -/
def slabL2Slices (T : ℝ) : SlabFields T ≃ₗᵢ[ℝ] TimeL2 T SpaceFields :=
  LinearIsometryEquiv.ofSurjective slabSlicesLinear (slabSlicesLinear_surjective T)

theorem slabL2Slices_ae {T : ℝ} (f : SlabFields T) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), slabL2Slices T f t x = f (t, x) :=
  slabSlicesToLp_ae f

set_option maxHeartbeats 650000 in
/-- A jointly measurable essentially bounded coefficient acts on the
iterated space by pointwise multiplication. -/
theorem exists_slabOperator_of_memLp {T C : ℝ} (hC : 0 ≤ C)
    {A : ℝ × Space → Space →L[ℝ] Space}
    (hA : MemLp A ∞ ((timeMeasure T).prod (volume : Measure Space)))
    (hb : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖A z‖ ≤ C) :
    ∃ M : TimeL2 T SpaceFields →L[ℝ] TimeL2 T SpaceFields, ‖M‖ ≤ C ∧
      ∀ u : TimeL2 T SpaceFields, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (M u t) x = A (t, x) (u t x) := by
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let e := slabL2Slices T
  let L := operatorFieldOnL2 μ (hA.toLp A)
  let M : TimeL2 T SpaceFields →L[ℝ] TimeL2 T SpaceFields :=
    e.toLinearIsometry.toContinuousLinearMap.comp (L.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  have hM (u : TimeL2 T SpaceFields) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), M u t x = A (t, x) (u t x) := by
    let f := e.symm u
    have hf : e f = u := e.apply_symm_apply u
    have hfu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), u t x = f (t, x) := by
      have h := slabL2Slices_ae f
      change ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), e f t x = f (t, x) at h
      rwa [hf] at h
    have hL : (L f : ℝ × Space → Space) =ᵐ[μ] fun z => A z (f z) := by
      filter_upwards [operatorFieldOnL2_ae μ (hA.toLp A) f, hA.coeFn_toLp] with z hz hAz
      exact hz.trans (congrArg (fun P : Space →L[ℝ] Space => P (f z)) hAz)
    filter_upwards [slabL2Slices_ae (L f), hfu, Measure.ae_ae_eq_curry_of_prod hL] with t ht hft hlt
    filter_upwards [ht, hft, hlt] with x htx hfx hlx
    exact (htx.trans hlx).trans (congrArg (A (t, x)) hfx.symm)
  refine ⟨M, M.opNorm_le_bound hC ?_, hM⟩
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hM u, Measure.ae_ae_of_ae_prod hb] with t ht htBound
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht, htBound] with x hx hxBound
  exact hx ▸ (A (t, x)).le_of_opNorm_le hxBound _

end ChaplyginBlowup.TimeSobolev
