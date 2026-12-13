import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement
import ChaplyginBlowup.AcousticMassCauchy
import ChaplyginBlowup.JacobiClosedCoercivity
import ChaplyginBlowup.FiniteSpatialSobolevContinuousTrace

/-! Physical norms are intrinsic to the open slab; continuous spatial
Sobolev paths identify the same residuals at its two endpoints. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff Interval BoundedContinuousFunction Topology RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem lpNorm_eq_of_ae {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} {f g : α → E} (h : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ := by
  have he : AEStronglyMeasurable f μ ↔ AEStronglyMeasurable g μ := ⟨fun hf => hf.congr h,fun hg => hg.congr h.symm⟩
  by_cases hf : AEStronglyMeasurable f μ
  · simp only [lpNorm,if_pos hf,if_pos (he.mp hf),eLpNorm_congr_ae h]
  · simp only [lpNorm,if_neg hf,if_neg (fun hg => hf (he.mpr hg))]

/-- The two curvature-related budgets and the weighted drift use the original
physical suprema and time integral, even if its time extension is replaced. -/
theorem physical_norms_eq_of_closed_background {T a R : ℝ} (hT : 0 < T)
    {C c : SpaceTime → ℝ} {V v : SpaceTime → Space}
    (hC : EqOn C c (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hV : EqOn V v (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    let μ := slabVolume T
    let G := relativeMassResidual (fun z => (C z)⁻¹) V
    let g := relativeMassResidual (fun z => (c z)⁻¹) v
    let B (z : SpaceTime) := ⟪V z,conjugatingLogGradient a R z.2⟫
    let b (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
    eLpNorm V ⊤ ((timeMeasure T).prod (volume : Measure Space)) =
      eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space)) ∧
    lpNorm (velocityJacobian V) ⊤ μ = lpNorm (velocityJacobian v) ⊤ μ ∧
    lpNorm G ⊤ μ = lpNorm g ⊤ μ ∧
    (∫ t in 0..T, lpNorm (fun x => G (t,x)) ⊤ (volume : Measure Space)) =
      (∫ t in 0..T, lpNorm (fun x => g (t,x)) ⊤ (volume : Measure Space)) ∧
    lpNorm B ⊤ μ = lpNorm b ⊤ μ ∧
    lpNorm (fun z => B z • velocityJacobian V z) ⊤ μ =
      lpNorm (fun z => b z • velocityJacobian v z) ⊤ μ := by
  intro μ G g B b
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hs : O ⊆ Icc (0:ℝ) T ×ˢ (univ : Set Space) := prod_mono Ioo_subset_Icc_self Subset.rfl
  obtain ⟨_,_,hJac,hMass,_,_,_⟩ := physical_coefficients_eqOn_of_closed_background hC hV
  have hB : EqOn B b O := fun z hz => congrArg (fun y : Space => ⟪y,conjugatingLogGradient a R z.2⟫) (hV (hs hz))
  refine ⟨?_,lpNorm_eq_of_ae (ae_slab_of_forall_interior fun _ hz => hJac hz),
    lpNorm_eq_of_ae (ae_slab_of_forall_interior fun _ hz => hMass hz),?_,
    lpNorm_eq_of_ae (ae_slab_of_forall_interior fun _ hz => hB hz),?_⟩
  · rw [← slabVolume_eq_prod]
    exact eLpNorm_congr_ae (ae_slab_of_forall_interior fun _ hz => hV (hs hz))
  · rw [intervalIntegral.integral_of_le hT.le,intervalIntegral.integral_of_le hT.le,← restrict_Ioo_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := T))] with t ht
    exact congrArg (fun q : Space → ℝ => lpNorm q ⊤ (volume : Measure Space)) (eq_spatial_slice_of_eqOn hMass ht)
  · exact lpNorm_eq_of_ae (ae_slab_of_forall_interior fun z hz => congrArg₂ (· • ·) (hB hz) (hJac hz))

/-- Two extra spatial derivatives supply bounded continuous representatives.
Their agreement with the physical field in the interior extends to both endpoints. -/
theorem sobolevTrace_represents_on_closed_of_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 2 ≤ m)
    (A : List Space → Trace T (HilbertSpatialL2 E)) (hA : ∀ t, HasSpatialWeakDerivativesTo m (fun l => A l t))
    {f : SpaceTime → E} (hc : ContinuousOn f (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hRep : ∀ t : Icc (0:ℝ) T, (t:ℝ) ∈ Ioo 0 T → (A [] t : Space → E) =ᵐ[volume] fun x => f (t,x)) :
    ∀ t : Icc (0:ℝ) T, (A [] t : Space → E) =ᵐ[volume] fun x => f (t,x) := by
  obtain ⟨D,hD⟩ := exists_finiteSobolev_boundedSpatialTrace m A hA
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let g (z : SpaceTime) := D [] (projIcc 0 T hT.le z.1) z.2
  have hg : Continuous g := continuous_eval.comp
    (((D []).continuous.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  have hSlice (t : Icc (0:ℝ) T) : (D [] t : Space → E) = fun x => g (t,x) := by
    funext x
    simp only [g,projIcc_val]
  have he : EqOn g f O := by
    intro z hz
    let t : Icc (0:ℝ) T := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    have h := ((hD [] hm t).symm.trans (hRep t hz.1))
    have hfc : Continuous (fun x : Space => f (t,x)) := hc.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ _⟩)
    exact (congrFun (hSlice t) z.2).symm.trans (congrFun (Measure.eq_of_ae_eq h (D [] t).continuous hfc) z.2)
  have hs : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hcl : S ⊆ closure O := by
    dsimp only [S,O]
    rw [closure_prod_eq,closure_Ioo hT.ne,closure_univ]
  have hClosed := he.of_subset_closure hg.continuousOn hc hs hcl
  intro t
  exact (hD [] hm t).trans (EventuallyEq.of_eq ((hSlice t).trans (eq_spatial_slice_of_eqOn hClosed t.property)))

theorem momentumResidualJacobian_continuousOn_of_two {O : Set SpaceTime} (hO : IsOpen O)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (hρ : ContDiffOn ℝ 2 ρ O)
    (hv : ContDiffOn ℝ 2 v O) (hn : ∀ z ∈ O, ρ z ≠ 0) :
    ContinuousOn (velocityJacobian (momentumResidual ρ v)) O := by
  have hh : ContDiffOn ℝ 2 (chaplyginEnthalpy ρ) O :=
    (contDiffOn_const.sub ((hρ.inv hn).pow 2)).div_const 2
  have hMat : ContDiffOn ℝ 1 (materialDerivative v v) O :=
    (hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const.prodMk (hv.of_le (by norm_num)))
  exact velocityJacobian_continuousOn_of_contDiffOne hO (hMat.add (spatialGradient_contDiffOn_one_of_two hO hh))

end ChaplyginBlowup.Acoustic
