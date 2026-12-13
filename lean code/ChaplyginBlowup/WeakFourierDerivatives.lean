import ChaplyginBlowup.BesselWeakGain
import ChaplyginBlowup.SpatialWeakCommutator
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Data.Nat.Choose.Sum

/-! Identify the Fourier transform of the actual weak coordinate jets.
Cancellation of the strictly positive Bessel denominator relates two
bounded multipliers before using the unbounded derivative symbol. -/

noncomputable section

open Filter MeasureTheory FourierTransform TemperedDistribution ContinuousLinearMap
open scoped SchwartzMap LineDeriv FourierTransform RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

theorem fourier_weakDerivative_axis_ae {u v : SpatialL2} (i : Fin 3)
    (h : IsSpatialWeakDerivative (axis i) u v) :
    ((𝓕 v : SpatialL2) : Space → ℂ) =ᵐ[volume] (fun ξ =>
      ((((2*Real.pi) • ξ) i : ℝ) : ℂ)*Complex.I*(𝓕 u) ξ) := by
  let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
  have hInject : Function.Injective D :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have hB : besselGradientL2 i u = besselL2 v := by
    apply hInject
    change ((besselGradientL2 i u : SpatialL2) : 𝓢'(Space,ℂ)) =
      ((besselL2 v : SpatialL2) : 𝓢'(Space,ℂ))
    rw [← physicalBesselGradientDist_of_L2,← physicalBesselDist_of_L2,
      ← physicalBesselDist_lineDeriv_comm,tempered_lineDeriv_of_isSpatialWeakDerivative h]
  have hv : IsWeightedTransform 0 v (𝓕 v) := by
    filter_upwards with ξ
    simp [weight]
  have hWeight := besselL2_gain hv
  rw [← hB] at hWeight
  let b (ξ : Space) := 1+‖(2*Real.pi) • ξ‖^2
  obtain ⟨A,hA,hE,hEval⟩ :
      ∃ (A : Space → ℂ →L[ℝ] ℂ) (hA : MemLp A ⊤ (volume : Measure Space)),
        𝓕 (besselGradientL2 i u) = spatialCoefficientL2 hA (𝓕 u) ∧
        ∀ ξ w, A ξ w = ((((2*Real.pi) • ξ) i / b ξ : ℝ)) • (Complex.I*w) := by
    unfold besselGradientL2
    exact ⟨_,_,fourier_fourierInv_eq _,fun _ _ => rfl⟩
  rw [IsWeightedTransform,hE] at hWeight
  filter_upwards [hWeight,spatialCoefficientL2_ae hA (𝓕 u)] with ξ hξ hG
  have hb : 0 < b ξ := by dsimp only [b]; positivity
  have hw : weight (0+2) ξ = b ξ := by
    unfold weight b
    norm_num
  let a : ℝ := ((2*Real.pi) • ξ) i
  change (𝓕 v : SpatialL2) ξ = (a:ℂ)*Complex.I*(𝓕 u) ξ
  rw [hξ,hG,hw,hEval,smul_smul]
  change (b ξ*(a/b ξ)) • (Complex.I*(𝓕 u) ξ) = _
  have hScale : b ξ*(a/b ξ) = a := by rw [mul_comm,div_mul_cancel₀ _ hb.ne']
  rw [hScale,Complex.real_smul,mul_assoc]

/-- The exact Fourier symbol of a genuine ordered weak derivative. -/
theorem fourier_weakDerivative_word_ae {m k : ℕ} (hk : k ≤ m)
    (U : List Space → SpatialL2) (hU : HasSpatialWeakDerivativesTo m U)
    (I : Fin k → Fin 3) :
    ((𝓕 (U (List.ofFn (fun i => axis (I i)))) : SpatialL2) : Space → ℂ) =ᵐ[volume] (fun ξ =>
      (∏ i : Fin k, ((((2*Real.pi) • ξ) (I i) : ℝ) : ℂ)*Complex.I) * (𝓕 (U [])) ξ) := by
  induction k with
  | zero =>
    filter_upwards with ξ
    simp
  | succ k ih =>
    let l := List.ofFn (fun i : Fin k => axis (I i.succ))
    have hl : l.length < m := by simp only [l,List.length_ofFn]; omega
    rw [List.ofFn_succ]
    have ha := fourier_weakDerivative_axis_ae (I 0) (hU l (axis (I 0)) hl)
    have hb := ih (by omega : k ≤ m) (fun i => I i.succ)
    filter_upwards [ha,hb] with ξ hξ htail
    change (𝓕 (U (axis (I 0)::l))) ξ = _
    rw [hξ]
    change (𝓕 (U l)) ξ = _ at htail
    rw [htail,Fin.prod_univ_succ]
    ring

private theorem squared_wordSymbols_sum (x : Space) (n : ℕ) :
    (∑ I : Fin n → Fin 3, ‖∏ j : Fin n, ((x (I j) : ℝ) : ℂ)*Complex.I‖^2) =
      (‖x‖^2)^n := by
  calc
    _ = ∑ I : Fin n → Fin 3, ∏ j : Fin n, ‖x (I j)‖^2 := by
      apply Finset.sum_congr rfl
      intro I _
      rw [Complex.norm_prod,← Finset.prod_pow]
      simp only [Complex.norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    _ = ∏ _j : Fin n, ∑ i : Fin 3, ‖x i‖^2 :=
      (Fintype.prod_sum (fun (_ : Fin n) (i : Fin 3) => ‖x i‖^2)).symm
    _ = _ := by rw [← PiLp.norm_sq_eq_of_L2]; simp

private theorem integral_sqNorm_spatialL2 (u : SpatialL2) :
    (∫ x, ‖u x‖^2 ∂(volume : Measure Space)) = ‖u‖^2 := by
  symm
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The manuscript's inhomogeneous weight at Fourier frequency `freq`,
in Mathlib's Plancherel normalization. -/
def scaledFourierWeight (s freq : ℝ) (ξ : Space) : ℝ :=
  (1+‖(freq⁻¹:ℝ) • ((2*Real.pi) • ξ)‖^2)^(s/2)

def IsScaledWeightedTransform (s freq : ℝ) (f G : SpatialL2) : Prop :=
  (⇑G) =ᵐ[volume] fun ξ => scaledFourierWeight s freq ξ • (𝓕 f) ξ

set_option maxHeartbeats 9700000 in
/-- Exact integer-order Fourier norm of the original weak spatial field.
The binomial coefficients arise from the manuscript's inhomogeneous
physical Fourier weight, including its factor of 2π. -/
theorem exists_scaledWeightedTransform_of_weakCoordinateJets {freq : ℝ} (hf : 0 < freq) (m : ℕ)
    (U : List Space → SpatialL2) (hU : HasSpatialWeakDerivativesTo m U) :
    ∃ G : SpatialL2, IsScaledWeightedTransform m freq (U []) G ∧
      ‖G‖^2 = ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(freq⁻¹^2)^k*
        ∑ I : Fin k → Fin 3, ‖U (List.ofFn (fun j => axis (I j)))‖^2 := by
  let w (k : ℕ) (I : Fin k → Fin 3) := U (List.ofFn (fun j => axis (I j)))
  let F (ξ : Space) := scaledFourierWeight m freq ξ • (𝓕 (U [])) ξ
  let Q (k : ℕ) (ξ : Space) := ∑ I : Fin k → Fin 3, ‖(𝓕 (w k I)) ξ‖^2
  have hInt (k : ℕ) (I : Fin k → Fin 3) :
      Integrable (fun ξ => ‖(𝓕 (w k I)) ξ‖^2) (volume : Measure Space) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (𝓕 (w k I))).1).mp (Lp.memLp _)
  have hQ (k : ℕ) : Integrable (Q k) (volume : Measure Space) :=
    integrable_finsetSum Finset.univ fun I _ => hInt k I
  have hAll : ∀ᵐ ξ ∂(volume : Measure Space), ∀ k : Fin (m+1), ∀ I : Fin k.val → Fin 3,
      (𝓕 (w k.val I)) ξ =
        (∏ j : Fin k.val, ((((2*Real.pi) • ξ) (I j) : ℝ) : ℂ)*Complex.I) * (𝓕 (U [])) ξ :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun I =>
      fourier_weakDerivative_word_ae (Nat.le_of_lt_succ k.isLt) U hU I
  have hP : (fun ξ => ‖F ξ‖^2) =ᵐ[volume] (fun ξ =>
      ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(freq⁻¹^2)^k*Q k ξ) := by
    filter_upwards [hAll] with ξ hξ
    let x : Space := (2*Real.pi) • ξ
    let y : ℂ := (𝓕 (U [])) ξ
    have hLayer (k : ℕ) (hk : k ≤ m) : Q k ξ = (‖x‖^2)^k*‖y‖^2 := by
      have he (I : Fin k → Fin 3) :
          (𝓕 (w k I)) ξ = (∏ j : Fin k, ((x (I j) : ℝ) : ℂ)*Complex.I)*y :=
        hξ ⟨k,Nat.lt_succ_of_le hk⟩ I
      simp only [Q,he,Complex.norm_mul,mul_pow,← Finset.sum_mul]
      rw [squared_wordSymbols_sum]
    have hWeight : (scaledFourierWeight m freq ξ)^2 = (1+‖freq⁻¹ • x‖^2)^m := by
      change ((1+‖freq⁻¹ • x‖^2)^((m:ℝ)/2))^2 = _
      rw [← Real.rpow_mul_natCast (by positivity), show (m:ℝ)/2*((2:ℕ):ℝ) = m by push_cast; ring,
        Real.rpow_natCast]
    have hWeight₀ : 0 ≤ scaledFourierWeight m freq ξ := Real.rpow_nonneg (by positivity) _
    change ‖scaledFourierWeight m freq ξ • y‖^2 = _
    rw [norm_smul,Real.norm_of_nonneg hWeight₀,mul_pow,hWeight,add_comm (1:ℝ),add_pow]
    simp only [one_pow,mul_one,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hLayer k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hf.le),mul_pow,mul_pow]
    ring
  have hWcont : Continuous (scaledFourierWeight (m:ℝ) freq) := by
    unfold scaledFourierWeight
    apply Continuous.rpow_const
    · fun_prop
    · intro x
      left
      positivity
  have hm : MemLp F 2 (volume : Measure Space) := by
    apply (memLp_two_iff_integrable_sq_norm
      (hWcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 (U []))))).2
    exact (integrable_finsetSum _ (fun k _ => (hQ k).const_mul ((m.choose k:ℝ)*(freq⁻¹^2)^k))).congr hP.symm
  let G := hm.toLp F
  refine ⟨G,hm.coeFn_toLp,?_⟩
  calc
    ‖G‖^2 = ∫ ξ, ‖G ξ‖^2 ∂(volume : Measure Space) := (integral_sqNorm_spatialL2 G).symm
    _ = ∫ ξ, ‖F ξ‖^2 ∂(volume : Measure Space) :=
      integral_congr_ae (hm.coeFn_toLp.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
    _ = ∫ ξ, ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(freq⁻¹^2)^k*Q k ξ ∂(volume : Measure Space) :=
      integral_congr_ae hP
    _ = ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(freq⁻¹^2)^k*∑ I : Fin k → Fin 3, ‖w k I‖^2 := by
      rw [integral_finsetSum _ (fun k _ => (hQ k).const_mul ((m.choose k:ℝ)*(freq⁻¹^2)^k))]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_const_mul]
      congr 1
      unfold Q
      rw [integral_finsetSum _ (fun i _ => hInt k i)]
      exact Finset.sum_congr rfl fun I _ =>
        (integral_sqNorm_spatialL2 (𝓕 (w k I))).trans
          (congrArg (fun z : ℝ => z^2) (Lp.norm_fourier_eq (w k I)))
    _ = _ := rfl

/-- Exact integer-order Fourier norm at unit frequency. -/
theorem exists_weightedTransform_of_weakCoordinateJets (m : ℕ)
    (U : List Space → SpatialL2) (hU : HasSpatialWeakDerivativesTo m U) :
    ∃ G : SpatialL2, IsWeightedTransform m (U []) G ∧
      ‖G‖^2 = ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
        ∑ I : Fin k → Fin 3, ‖U (List.ofFn (fun j => axis (I j)))‖^2 := by
  obtain ⟨G,hG,hN⟩ := exists_scaledWeightedTransform_of_weakCoordinateJets (freq := 1) zero_lt_one m U hU
  exact ⟨G,by simpa only [IsScaledWeightedTransform,IsWeightedTransform,scaledFourierWeight,
    weight,inv_one,one_smul] using hG,by simpa only [inv_one,one_pow,mul_one] using hN⟩

end ChaplyginBlowup.Sobolev
