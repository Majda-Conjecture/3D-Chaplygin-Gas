import ChaplyginBlowup.ProfileCylinderScaledTimeIterate
import ChaplyginBlowup.ProfileCylinderRadialWeight
import ChaplyginBlowup.ProfilePhaseTraceWeight

/-! Obtain the differentiated weighted time profiles which enter the
closed Sobolev graph. The ordinary derivatives are supplied as measured
words in the original radial cylinder measure. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 16000000 in
/-- Pay the finite time offset before taking the one-derivative angular
trace. The same frequency remains in the actual iterated profile. -/
theorem phaseScaledTimeOperatorWithin_weightedTensor_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T freq a R A r C H : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (ha : |a| ≤ (3:ℝ)/2)
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hr : 1 ≤ r) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (φ : SpaceTime → ℝ) (F : SpaceTime × ℝ → E) (Q o : ℕ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let ψ (z : ℝ × (Space × ℝ)) := fderivWithin ℝ φ S (z.1,z.2.1) (1,0)
    let W (z : SpaceTime × ℝ) := conjugatingWeight a R z.1.2 • F z
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) (2*Real.pi)))
    let A₀ := max A 33
    let r₀ := 6*r
    let K := 1+3*((Q:ℝ)+1)*‖(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖*C
    let D := Q+o
    let A₁ := A₀+(1+A₀)
    let M := K^Q*(3*H)*r₀^D*Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+(D:ℝ))^16)
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ (t : I) j, j < Q → ∀ l x,
      ‖orderedWordJet d (profileSlabTimeSlice T ψ j t) x l‖ ≤ C*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ Q → ∀ l, let u := profileSlabTimeWordJet d 1 (cylinderProfile F) j t l
      MemLp u 2 (profileCylinderMeasure a R) ∧ lpNorm u 2 (profileCylinderMeasure a R) ≤ H*weight (l+j+o) A r) →
    0 ≤ M ∧ ContDiffOn ℝ ∞ W Ω ∧ ∀ i ≤ Q, ∀ (t : I) m,
      let P := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i]) W
      eLpNorm (iteratedFDeriv ℝ m (fun y : Space × ℝ => P ((t,y.1),y.2))) 2 ν ≤
        ENNReal.ofReal (M*weight m A₁ (4*r₀)) := by
  intro I S Ω d ψ W ν A₀ r₀ K D A₁ M hφ hF hψ hWords
  have hr₀ : 1 ≤ r₀ := by dsimp only [r₀]; linarith
  have hA₀ := hA.trans (le_max_left A 33)
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; linarith
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact le_add_of_nonneg_right (by positivity)
  have hM : 0 ≤ M := by
    dsimp only [M]
    have := zero_le_one.trans hr₀
    have := zero_le_one.trans hK
    positivity
  have hW : ContDiffOn ℝ ∞ W Ω :=
    ((conjugatingWeight_contDiff a R).comp (contDiff_snd.comp contDiff_fst)).contDiffOn.smul hF
  refine ⟨hM,hW,?_⟩
  have hMono (n : ℕ) : weight n A r ≤ weight n A₀ r₀ := by
    have hrr : r ≤ r₀ := by dsimp only [r₀]; linarith
    unfold weight
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hr) hrr n) (sq_nonneg _)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact Real.exp_nonneg _
    · have := zero_le_one.trans hr₀
      positivity
  have hScaled := phaseScaledTimeOperatorWithin_iterate_mixedWord_le (ν := ν) hT hf hA₀
    (zero_le_one.trans hr₀) hC (show 0 ≤ 3*H by positivity) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    φ W Q o hφ hW
    (fun t j hj l x => (hψ t j hj l x).trans (mul_le_mul_of_nonneg_left (hMono _) hC))
    (fun t j hj l => by
      exact profileCylinder_radialWeight_mixedWord_le hT ha hR hA hr hH (cylinderProfile F) t l j o
        (cylinderProfile_contDiffOn hF) (fun m _ => hWords t j hj m))
  intro i hi t m P
  have hJ := hScaled i 0 (by simpa only [Nat.zero_add] using hi) t m
  let f (y : Space × ℝ) := P ((t,y.1),y.2)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hP (j : ℕ) : ContDiffOn ℝ ∞ (((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[j]) W) Ω := by
    induction j with
    | zero => exact hW
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact phaseScaledTimeOperatorWithin_smooth hs freq⁻¹ hφ ih
  have hf' : ContDiff ℝ ∞ f := by
    have hTime := profileSlabTimeSlice_contDiff hT (cylinderProfile_contDiffOn (hP i)) 0 t
    have he : profileSlabTimeSlice T (cylinderProfile P) 0 t = f := by
      funext x
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero,cylinderProfile,f]
    rwa [he] at hTime
  have hWords' : let J (y : Space × ℝ) := orderedWordJet d f y m
      MemLp J 2 ν ∧ lpNorm J 2 ν ≤ M*weight m A₁ r₀ := by
    dsimp only
    have he : profileSlabTimeSlice T (cylinderProfile P) 0 t = f := by
      funext y
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero,cylinderProfile,f]
    have hAt : MemLp (fun y => orderedWordJet d f y m) 2 ν ∧
        lpNorm (fun y => orderedWordJet d f y m) 2 ν ≤ K^i*(3*H)*weight (m+(o+i)) A₀ r₀ := by
      change MemLp (fun y => 1 • orderedWordJet d (profileSlabTimeSlice T (cylinderProfile P) 0 t) y m) 2 ν ∧
        lpNorm (fun y => 1 • orderedWordJet d (profileSlabTimeSlice T (cylinderProfile P) 0 t) y m) 2 ν ≤ _ at hJ
      simpa only [he,one_smul,Nat.add_zero,K,A₀] using hJ
    refine ⟨hAt.1,hAt.2.trans ?_⟩
    have hΔ : o+i ≤ D := by dsimp only [D]; omega
    have hPos := Angle.phaseTraceShiftConstant_pos.le
    have hCap : (1+((o+i:ℕ):ℝ))^16 ≤ (1+(D:ℝ))^16 := by
      apply pow_le_pow_left₀ (by positivity)
      have hCast : ((o+i:ℕ):ℝ) ≤ (D:ℝ) := by exact_mod_cast hΔ
      linarith only [hCast]
    have hShift := ((Classical.choose_spec lemma_3_4).2 m (o+i) A₀ 0 r₀ 1
      hA₀ le_rfl hr₀ zero_lt_one le_rfl).1
    have hPay : weight (m+(o+i)) A₀ r₀ ≤
        r₀^D*Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+(D:ℝ))^16)*weight m A₁ r₀ := by
      have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCap (by positivity :
        0 ≤ Angle.phaseTraceShiftConstant*(1+A₀)))
      have hϑ : weight (m+(o+i)) A₀ r₀ ≤
          r₀^(o+i)*Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+((o+i:ℕ):ℝ))^16)*weight m A₁ r₀ := by
        simpa only [A₁,Angle.phaseTraceShiftConstant,zero_mul,Real.exp_zero,one_mul,add_zero,inv_one,one_pow,mul_one]
          using hShift
      exact hϑ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ hr₀ hΔ) hE (Real.exp_nonneg _)
          (pow_nonneg (zero_le_one.trans hr₀) _)) (by unfold weight; positivity))
    calc
      _ ≤ (K^Q*(3*H))*(r₀^D*Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+(D:ℝ))^16)*weight m A₁ r₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hi) (by positivity)) hPay
          (by unfold weight; positivity) (by have := zero_le_one.trans hK; positivity)
      _ = _ := by dsimp only [M]; ring
  have hMeasure : profileCylinderMeasure 0 R = ν := by
    rw [profileCylinderMeasure_zero_weight,restrict_Ico_eq_restrict_Ioc]
  have h := profileCylinder_weighted_tensor_le_of_wordJet (a := 0) (R := R) hf' m
    (show MemLp (fun y => orderedWordJet d f y m) 2 (profileCylinderMeasure 0 R) ∧
      lpNorm (fun y => orderedWordJet d f y m) 2 (profileCylinderMeasure 0 R) ≤ M*weight m A₁ r₀ by
      rw [hMeasure]
      exact hWords')
  have hUnweighted : MemLp (iteratedFDeriv ℝ m f) 2 ν ∧
      lpNorm (iteratedFDeriv ℝ m f) 2 ν ≤ M*weight m A₁ (4*r₀) := by
    simpa only [conjugatingWeight,zero_div,Real.rpow_zero,one_smul] using h
  rw [← ofReal_lpNorm hUnweighted.1]
  exact ENNReal.ofReal_le_ofReal hUnweighted.2

end ChaplyginBlowup.Acoustic
