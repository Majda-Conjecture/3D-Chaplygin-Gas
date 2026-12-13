import ChaplyginBlowup.WeakFourierDerivatives
import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! Recover genuine finite weak derivatives from the integer Fourier
norm used for the original forcing. The bounded normalized symbols
act as contractions on each physical L² slice. -/

noncomputable section

open Set Filter MeasureTheory FourierTransform TemperedDistribution ContinuousLinearMap
open scoped ContDiff ENNReal SchwartzMap LineDeriv FourierTransform Laplacian

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

private def derivativeSymbol (i : Fin 3) (ξ : Space) : ℂ :=
  ((((2*Real.pi) • ξ) i : ℝ) : ℂ)*Complex.I

set_option maxHeartbeats 5600000 in
private theorem weakDerivative_of_fourier_symbol {u v : SpatialL2} (i : Fin 3)
    (h : ((𝓕 v : SpatialL2) : Space → ℂ) =ᵐ[volume] fun ξ => derivativeSymbol i ξ*(𝓕 u) ξ) :
    IsSpatialWeakDerivative (axis i) u v := by
  let b (ξ : Space) := 1+‖(2*Real.pi) • ξ‖^2
  let a (ξ : Space) : ℝ := ((2*Real.pi) • ξ) i
  obtain ⟨A,hA,hAF,hAval⟩ :
      ∃ (A : Space → ℂ →L[ℝ] ℂ) (hA : MemLp A ∞ (volume : Measure Space)),
        𝓕 (besselGradientL2 i u) = spatialCoefficientL2 hA (𝓕 u) ∧
        ∀ ξ z, A ξ z = (a ξ/b ξ) • (Complex.I*z) := by
    unfold besselGradientL2
    exact ⟨_,_,fourier_fourierInv_eq _,fun _ _ => rfl⟩
  obtain ⟨B,hB,hBF,hBval⟩ :
      ∃ (B : Space → ℂ →L[ℝ] ℂ) (hB : MemLp B ∞ (volume : Measure Space)),
        𝓕 (besselL2 v) = spatialCoefficientL2 hB (𝓕 v) ∧
        ∀ ξ z, B ξ z = (b ξ)⁻¹ • z := by
    unfold besselL2
    exact ⟨_,_,fourier_fourierInv_eq _,fun _ _ => rfl⟩
  have he : besselGradientL2 i u = besselL2 v := by
    apply (Lp.fourierTransformₗᵢ Space ℂ).injective
    change (𝓕 (besselGradientL2 i u) : SpatialL2) = 𝓕 (besselL2 v)
    rw [hAF,hBF]
    apply Lp.ext
    filter_upwards [h,spatialCoefficientL2_ae hA (𝓕 u),spatialCoefficientL2_ae hB (𝓕 v)]
      with ξ hξ h₁ h₂
    rw [h₁,h₂,hAval,hBval,hξ]
    change (a ξ/b ξ) • (Complex.I*(𝓕 u) ξ) = (b ξ)⁻¹ • (((a ξ:ℝ):ℂ)*Complex.I*(𝓕 u) ξ)
    simp only [div_eq_mul_inv,Complex.real_smul,Complex.ofReal_mul]
    ring
  have hd : physicalBesselDist (∂_{axis i} (u : 𝓢'(Space,ℂ))) =
      physicalBesselDist (v : 𝓢'(Space,ℂ)) := by
    rw [physicalBesselDist_lineDeriv_comm,physicalBesselGradientDist_of_L2,
      physicalBesselDist_of_L2,he]
  apply isSpatialWeakDerivative_of_tempered
  have hInject : Function.Injective physicalBesselDist := by
    intro x y hxy
    have h' := congrArg (fun z : 𝓢'(Space,ℂ) => z-Δ z) hxy
    simpa only [physicalElliptic_besselDist] using h'
  exact hInject hd

private def wordSymbol (I : List (Fin 3)) (ξ : Space) : ℂ :=
  (I.map fun i => derivativeSymbol i ξ).prod

private theorem norm_wordSymbol_le (I : List (Fin 3)) (ξ : Space) :
    ‖wordSymbol I ξ‖ ≤ (Real.sqrt (1+‖(2*Real.pi) • ξ‖^2))^I.length := by
  let s := (2*Real.pi) • ξ
  let d := Real.sqrt (1+‖s‖^2)
  have hAxis (i : Fin 3) : ‖derivativeSymbol i ξ‖ ≤ d := by
    simp only [derivativeSymbol,Complex.norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    apply (PiLp.norm_apply_le s i).trans
    rw [← Real.sqrt_sq (norm_nonneg s)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
  induction I with
  | nil => simp [wordSymbol]
  | cons i I ih =>
    change ‖derivativeSymbol i ξ*wordSymbol I ξ‖ ≤ d^(I.length+1)
    rw [norm_mul,pow_succ']
    exact mul_le_mul (hAxis i) ih (norm_nonneg _) (Real.sqrt_nonneg _)

private theorem weight_eq_sqrt_pow (m : ℕ) (ξ : Space) :
    weight m ξ = (Real.sqrt (1+‖(2*Real.pi) • ξ‖^2))^m := by
  rw [weight,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

private theorem weight_positive (m : ℕ) (ξ : Space) : 0 < weight m ξ :=
  Real.rpow_pos_of_pos (by positivity) _

private def normalizedWordSymbol (m : ℕ) (I : List (Fin 3)) (ξ : Space) : ℂ :=
  (weight m ξ)⁻¹ • wordSymbol I ξ

private theorem norm_normalizedWordSymbol_le {m : ℕ} {I : List (Fin 3)} (hI : I.length ≤ m) (ξ : Space) :
    ‖normalizedWordSymbol m I ξ‖ ≤ 1 := by
  have hD : 1 ≤ Real.sqrt (1+‖(2*Real.pi) • ξ‖^2) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  rw [normalizedWordSymbol,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (weight_positive m ξ).le),
    ← div_eq_inv_mul,div_le_one (weight_positive m ξ),weight_eq_sqrt_pow]
  exact (norm_wordSymbol_le I ξ).trans (pow_le_pow_right₀ hD hI)

private def normalizedWordCoefficient (m : ℕ) (I : List (Fin 3)) (ξ : Space) : ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℂ ℂ) (normalizedWordSymbol m I ξ)).restrictScalars ℝ

private theorem norm_normalizedWordCoefficient_le {m : ℕ} {I : List (Fin 3)} (hI : I.length ≤ m)
    (ξ : Space) : ‖normalizedWordCoefficient m I ξ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖normalizedWordSymbol m I ξ*z‖ ≤ 1*‖z‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_normalizedWordSymbol_le hI ξ) (norm_nonneg _)

private theorem normalizedWordCoefficient_memLp {m : ℕ} {I : List (Fin 3)} (hI : I.length ≤ m) :
    MemLp (normalizedWordCoefficient m I) ∞ (volume : Measure Space) := by
  have hScale : Continuous (fun ξ : Space => (2*Real.pi) • ξ) :=
    (((2*Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space)).continuous
  have hAxis (i : Fin 3) : Continuous (derivativeSymbol i) := by
    unfold derivativeSymbol
    exact (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp hScale)).mul continuous_const
  have hW (I : List (Fin 3)) : Continuous (wordSymbol I) := by
    induction I with
    | nil => exact continuous_const
    | cons i I ih =>
      change Continuous (fun ξ => derivativeSymbol i ξ*wordSymbol I ξ)
      exact (hAxis i).mul ih
  have hweight : Continuous (weight (m:ℝ)) := by
    unfold weight
    refine Continuous.rpow_const (continuous_const.add (hScale.norm.pow 2)) (fun ξ => Or.inl ?_)
    positivity
  have hN : Continuous (normalizedWordSymbol m I) :=
    (hweight.inv₀ (fun ξ => (weight_positive m ξ).ne')).smul (hW I)
  have hC : Continuous (normalizedWordCoefficient m I) := by
    exact (restrictScalarsIsometry ℂ ℂ ℂ ℝ ℝ).continuous.comp
      ((ContinuousLinearMap.mul ℂ ℂ).continuous.comp hN)
  exact memLp_top_of_bound hC.aestronglyMeasurable 1
    (Eventually.of_forall (norm_normalizedWordCoefficient_le hI))

/-- Continuous operator from a weighted Fourier representative to its
physical derivative at one ordered coordinate word. -/
def fourierInputWord (m : ℕ) (I : List (Fin 3)) : SpatialL2 →L[ℝ] SpatialL2 :=
  if h : I.length ≤ m then
    ((fourierInvCLM ℂ SpatialL2).restrictScalars ℝ).comp
      (spatialCoefficientL2 (normalizedWordCoefficient_memLp h))
  else 0

theorem norm_fourierInputWord_apply_le (m : ℕ) (I : List (Fin 3)) (G : SpatialL2) :
    ‖fourierInputWord m I G‖ ≤ ‖G‖ := by
  rw [fourierInputWord]
  split_ifs with h
  · change ‖(Lp.fourierTransformₗᵢ Space ℂ).symm
        (spatialCoefficientL2 (normalizedWordCoefficient_memLp h) G)‖ ≤ ‖G‖
    rw [LinearIsometryEquiv.norm_map]
    have hA := spatialCoefficientL2_norm_le (normalizedWordCoefficient_memLp h) zero_le_one
      (Eventually.of_forall (norm_normalizedWordCoefficient_le h))
    simpa only [one_mul] using (spatialCoefficientL2 (normalizedWordCoefficient_memLp h)).le_of_opNorm_le hA G
  · simp

private theorem fourierInputWord_represents {m : ℕ} {U G : SpatialL2} (h : IsWeightedTransform m U G)
    (I : List (Fin 3)) (hI : I.length ≤ m) :
    ((𝓕 (fourierInputWord m I G) : SpatialL2) : Space → ℂ) =ᵐ[volume]
      fun ξ => wordSymbol I ξ*(𝓕 U) ξ := by
  rw [fourierInputWord,dif_pos hI]
  let W : SpatialL2 := spatialCoefficientL2 (normalizedWordCoefficient_memLp hI) G
  change ((𝓕 ((𝓕⁻ W) : SpatialL2) : SpatialL2) : Space → ℂ) =ᵐ[volume] _
  rw [fourier_fourierInv_eq]
  change (spatialCoefficientL2 (normalizedWordCoefficient_memLp hI) G : Space → ℂ) =ᵐ[volume] _
  filter_upwards [h,spatialCoefficientL2_ae (normalizedWordCoefficient_memLp hI) G] with ξ hG hA
  rw [hA,hG]
  change ((weight m ξ)⁻¹ • wordSymbol I ξ)*(weight m ξ • (𝓕 U) ξ) = _
  rw [smul_mul_smul_comm,inv_mul_cancel₀ (weight_positive m ξ).ne',one_smul]

theorem fourierInputWord_nil {m : ℕ} {U G : SpatialL2} (h : IsWeightedTransform m U G) :
    fourierInputWord m [] G = U := by
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  change (𝓕 (fourierInputWord m [] G) : SpatialL2) = 𝓕 U
  apply Lp.ext
  simpa only [wordSymbol,List.map_nil,List.prod_nil,one_mul] using
    fourierInputWord_represents h [] (Nat.zero_le m)

theorem fourierInputWord_weakDerivative {m : ℕ} {U G : SpatialL2} (h : IsWeightedTransform m U G)
    (I : List (Fin 3)) (hI : I.length < m) (i : Fin 3) :
    IsSpatialWeakDerivative (axis i) (fourierInputWord m I G) (fourierInputWord m (i::I) G) := by
  apply weakDerivative_of_fourier_symbol
  filter_upwards [fourierInputWord_represents h I hI.le,
    fourierInputWord_represents h (i::I) (Nat.succ_le_of_lt hI)] with ξ hx hy
  rw [hx,hy]
  change (derivativeSymbol i ξ*wordSymbol I ξ)*(𝓕 U) ξ = _
  rw [mul_assoc]

set_option maxHeartbeats 7600000 in
/-- The Fourier description of the given forcing on the finite time
interval produces its weak spatial derivatives in the same time L²
space, with each coordinate norm bounded by the original H^m norm. -/
theorem exists_timeL2_weakSpatialJets_of_weightedTransform {T : ℝ} (m : ℕ)
    (U G : TimeL2 T SpatialL2)
    (h : ∀ᵐ t ∂timeMeasure T, IsWeightedTransform m (U t) (G t)) :
    ∃ F : List Space → TimeL2 T SpatialL2, F [] = U ∧
      HasTimeL2SpatialWeakDerivativesTo m F ∧
      ∀ I : List (Fin 3), ‖F (I.map axis)‖ ≤ ‖G‖ := by
  let τ := timeMeasure T
  let F (I : List (Fin 3)) := (fourierInputWord m I).compLpL 2 τ G
  have hF : ∀ᵐ t ∂τ, ∀ I : List (Fin 3), F I t = fourierInputWord m I (G t) :=
    ae_all_iff.mpr fun I => (fourierInputWord m I).coeFn_compLpL G
  have hF₀ : F [] = U := by
    apply Lp.ext
    filter_upwards [h,hF] with t ht hFt
    exact (hFt []).trans (fourierInputWord_nil ht)
  have hWeak : ∀ᵐ t ∂τ, ∀ (I : List (Fin 3)), I.length < m →
      ∀ i, IsSpatialWeakDerivative (axis i) (F I t) (F (i::I) t) := by
    filter_upwards [h,hF] with t ht hFt
    intro I hI i
    rw [hFt I,hFt (i::I)]
    exact fourierInputWord_weakDerivative ht I hI i
  refine ⟨fun l => coordinateJetEvaluation l F, (coordinateJetEvaluation_nil F).trans hF₀,
    fun l e hl => coordinateJetEvaluation_timeL2_finiteWeakDerivative F hWeak l hl e,?_⟩
  intro I
  change ‖coordinateJetEvaluation (I.map axis) F‖ ≤ ‖G‖
  rw [coordinateJetEvaluation_map_axis]
  have hA : ‖fourierInputWord m I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun w => by simpa only [one_mul] using norm_fourierInputWord_apply_le m I w)
  have hA' := ((fourierInputWord m I).norm_compLpL_le (p := 2) (μ := τ)).trans hA
  exact (((fourierInputWord m I).compLpL 2 τ).le_of_opNorm_le hA' G).trans_eq (one_mul _)

set_option maxHeartbeats 6200000 in
theorem exists_real_timeL2_weakSpatialJets_of_weightedTransform {T : ℝ} (m : ℕ)
    (U G : TimeL2 T SpatialL2) (f : SpaceTime → ℝ)
    (h : ∀ᵐ t ∂timeMeasure T, IsWeightedTransform m (U t) (G t))
    (hf : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U t x = (f (t,x):ℂ)) :
    ∃ F : List Space → TimeL2 T (HilbertSpatialL2 ℝ),
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), F [] t x = f (t,x)) ∧
      HasTimeL2SpatialWeakDerivativesTo m F ∧
      ∀ I : List (Fin 3), ‖F (I.map axis)‖ ≤ ‖G‖ := by
  obtain ⟨D,hD₀,hD,hNorm⟩ := exists_timeL2_weakSpatialJets_of_weightedTransform m U G h
  let P := Complex.reCLM.compLpL 2 (volume : Measure Space)
  let Q := P.compLpL 2 (timeMeasure T)
  have hRe : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa only [Complex.reCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_re_le_norm x
  have hP : ‖P‖ ≤ 1 :=
    (Complex.reCLM.norm_compLpL_le (p := 2) (μ := (volume : Measure Space))).trans hRe
  have hQ : ‖Q‖ ≤ 1 :=
    (P.norm_compLpL_le (p := 2) (μ := timeMeasure T)).trans hP
  refine ⟨fun l => Q (D l),?_,hD.map P (fun _ _ _ he => he.compLpL Complex.reCLM),?_⟩
  · change ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Q (D []) t x = f (t,x)
    rw [hD₀]
    filter_upwards [P.coeFn_compLpL U,hf] with t htime hspace
    change Q U t = P (U t) at htime
    rw [htime]
    filter_upwards [Complex.reCLM.coeFn_compLpL (U t),hspace] with x hx hu
    exact hx.trans (by simpa only [Complex.reCLM_apply,Complex.ofReal_re] using congrArg Complex.re hu)
  · intro I
    exact ((Q.le_of_opNorm_le hQ _).trans_eq (one_mul _)).trans (hNorm I)

set_option maxHeartbeats 8100000 in
/-- The lower-order forcing norms refer to the same physical source.
They are obtained by multiplying the given top-order Fourier field by
the reciprocal Bessel weight. -/
theorem exists_monotone_timeL2_weightedTransforms {T : ℝ} (m : ℕ)
    (U H : TimeL2 T SpatialL2) (hH : ∀ᵐ t ∂timeMeasure T, IsWeightedTransform m (U t) (H t)) :
    ∃ G : ℕ → TimeL2 T SpatialL2, G m = H ∧
      (∀ j : ℕ, ∀ᵐ t ∂timeMeasure T, IsWeightedTransform ((min j m : ℕ) : ℝ) (U t) (G j t)) ∧
      Monotone (fun j => ‖G j‖) := by
  let τ := timeMeasure T
  let C (j : ℕ) := normalizedWordCoefficient (m-min j m) []
  have hC (j : ℕ) : MemLp (C j) ∞ (volume : Measure Space) :=
    normalizedWordCoefficient_memLp (Nat.zero_le (m-min j m) : ([] : List (Fin 3)).length ≤ _)
  let A (j : ℕ) := spatialCoefficientL2 (hC j)
  let G (j : ℕ) := (A j).compLpL 2 τ H
  have hG (j : ℕ) : ∀ᵐ t ∂τ, IsWeightedTransform ((min j m : ℕ) : ℝ) (U t) (G j t) := by
    filter_upwards [hH,(A j).coeFn_compLpL H] with t ht hg
    change G j t = A j (H t) at hg
    rw [hg]
    change (H t : Space → ℂ) =ᵐ[volume] fun ξ => weight m ξ • (𝓕 (U t)) ξ at ht
    change (A j (H t) : Space → ℂ) =ᵐ[volume] fun ξ => weight ((min j m : ℕ) : ℝ) ξ • (𝓕 (U t)) ξ
    filter_upwards [ht,spatialCoefficientL2_ae (hC j) (H t)] with ξ hh hx
    rw [hx,hh]
    let k := min j m
    change (((weight ((m-k : ℕ) : ℝ) ξ)⁻¹ • wordSymbol [] ξ)* (weight m ξ • (𝓕 (U t)) ξ)) = _
    simp only [wordSymbol,List.map_nil,List.prod_nil,smul_mul_assoc,one_mul,smul_smul]
    have he : weight m ξ = weight ((m-k : ℕ) : ℝ) ξ*weight k ξ := by
      simp only [weight_eq_sqrt_pow]
      rw [← pow_add,Nat.sub_add_cancel (show k ≤ m from min_le_right _ _)]
    rw [he,← mul_assoc,inv_mul_cancel₀ (weight_positive (m-k) ξ).ne',one_mul]
  refine ⟨G,?_,hG,?_⟩
  · apply Lp.ext
    filter_upwards [hG m,hH] with t ht hh
    have h' : IsWeightedTransform m (U t) (G m t) := by simpa only [min_self] using ht
    apply Lp.ext
    filter_upwards [h',hh] with ξ h₁ h₂
    exact h₁.trans h₂.symm
  · intro j k hjk
    have hPoint : ∀ᵐ t ∂τ, ‖G j t‖ ≤ ‖G k t‖ := by
      filter_upwards [hG j,hG k] with t hj hk
      rw [Lp.norm_def,Lp.norm_def]
      apply ENNReal.toReal_mono (Lp.memLp (G k t)).eLpNorm_ne_top
      apply eLpNorm_mono_ae
      filter_upwards [hj,hk] with ξ h₁ h₂
      rw [h₁,h₂,norm_smul,norm_smul,Real.norm_of_nonneg (weight_positive (min j m) ξ).le,
        Real.norm_of_nonneg (weight_positive (min k m) ξ).le]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [weight_eq_sqrt_pow,weight_eq_sqrt_pow]
      apply pow_le_pow_right₀ _ (min_le_min_right _ hjk)
      calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    change ‖G j‖ ≤ ‖G k‖
    rw [Lp.norm_def,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp (G k)).eLpNorm_ne_top (eLpNorm_mono_ae hPoint)

end ChaplyginBlowup.Sobolev
