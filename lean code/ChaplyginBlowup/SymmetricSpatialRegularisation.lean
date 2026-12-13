import ChaplyginBlowup.ProjectedSpatialMollifier
import ChaplyginBlowup.SpatialSymmetricEnergy
import ChaplyginBlowup.BoundedSlabEvolution
import ChaplyginBlowup.BoundedEvolutionEnergy

/-! Bounded spatial approximations of the symmetric first-order evolution.
All energy bounds are independent of the approximation radius. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- Use the same smoothing operator on the input and on the output.
The constraint projection is fixed in time and commutes with spatial smoothing. -/
def spatialRegularisedGenerator (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (A : Fin 3 → L² →L[ℝ] L²) (B : L² →L[ℝ] L²) :
    L² →L[ℝ] L² :=
  let P := W.starProjection
  let J := (spatialMollifier n).comp P
  J.comp ((∑ i : Fin 3, (A i).comp ((spatialMollifierDerivative n (axis i)).comp P)) + B.comp J)

omit [CompleteSpace K] in
theorem spatialRegularisedGenerator_continuousOn (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    {T : ℝ} (A : ℝ → Fin 3 → L² →L[ℝ] L²) (B : ℝ → L² →L[ℝ] L²)
    (hA : ∀ i, ContinuousOn (fun t => A t i) (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    ContinuousOn (fun t => spatialRegularisedGenerator n W (A t) (B t)) (Icc 0 T) := by
  unfold spatialRegularisedGenerator
  refine continuousOn_const.clm_comp ((continuousOn_finsetSum _ fun i _ => ?_).add
    (hB.clm_comp continuousOn_const))
  exact (hA i).clm_comp continuousOn_const

set_option maxHeartbeats 1900000 in
theorem spatialRegularisedGenerator_quadratic_bound (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {A : Fin 3 → Space → K →L[ℝ] K} (hm : ∀ i, MemLp (A i) ∞ (volume : Measure Space))
    (hA : ∀ i, ContDiff ℝ 1 (A i))
    {D : Fin 3 → ℝ} (hD : ∀ i, 0 ≤ D i) (hAD : ∀ i x, ‖fderiv ℝ (A i) x‖ ≤ D i)
    (hS : ∀ i, ∀ᵐ x ∂(volume : Measure Space), ∀ u v : K, ⟪u,A i x v⟫ = ⟪A i x u,v⟫)
    (B : L² →L[ℝ] L²) {b : ℝ} (hb : 0 ≤ b) (hB : ‖B‖ ≤ b) (z : L²) :
    ⟪z,spatialRegularisedGenerator n W (fun i => spatialCoefficientL2 (hm i)) B z⟫ ≤
      ((∑ i : Fin 3, (D i * ‖axis i‖) / 2) + b) * ‖z‖^2 := by
  let J := spatialMollifier (K := K) n
  let P := W.starProjection
  let U := J (P z)
  have hJ : ∀ x, P (J x) = J (P x) := spatialTranslationAverage_commute _ _ _ P hW
  have hPush (x : L²) : ⟪z,J (P x)⟫ = ⟪U,x⟫ := by
    rw [← hJ x,← W.inner_starProjection_left_eq_right,spatialMollifier_inner]
  have hU : ‖U‖ ≤ ‖z‖ := calc
    _ ≤ 1 * ‖P z‖ := J.le_of_opNorm_le (spatialMollifier_norm_le n) _
    _ ≤ _ := by rw [one_mul]; exact W.norm_starProjection_apply_le _
  simp only [spatialRegularisedGenerator,comp_apply,add_apply,sum_apply]
  rw [show W.starProjection = P from rfl,show spatialMollifier n = J from rfl,hPush,inner_add_right,inner_sum]
  have h₁ (i : Fin 3) :
      ⟪U,spatialCoefficientL2 (hm i) (spatialMollifierDerivative n (axis i) (P z))⟫ ≤
        ((D i * ‖axis i‖) / 2) * ‖U‖^2 :=
    spatialCoefficient_principal_inner_le (hm i) (hA i) (hD i) (hAD i) (hS i)
      (spatialMollifier_hasWeakDerivative n (axis i) (P z))
  have h₂ : ⟪U,B U⟫ ≤ b * ‖U‖^2 := calc
    _ ≤ ‖U‖ * ‖B U‖ := real_inner_le_norm _ _
    _ ≤ ‖U‖ * (b * ‖U‖) := mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB U) (norm_nonneg _)
    _ = _ := by ring
  calc
    _ ≤ (∑ i : Fin 3, ((D i * ‖axis i‖) / 2) * ‖U‖^2) + b * ‖U‖^2 :=
      add_le_add (Finset.sum_le_sum fun i _ => h₁ i) h₂
    _ = ((∑ i : Fin 3, (D i * ‖axis i‖) / 2) + b) * ‖U‖^2 := by
      rw [add_mul,Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hU 2)
      (add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hD i) (norm_nonneg _)) (by norm_num)) hb)


set_option maxHeartbeats 3500000 in
/-- Construct the actual regularised evolution with data and source in the
same fixed projection space. This proof constructs a solution for every
smoothing scale and controls it independently of that scale. -/
theorem exists_symmetricSpatialRegularisation {T : ℝ} (hT : 0 ≤ T)
    (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (A : ℝ → Fin 3 → Space → K →L[ℝ] K) (hm : ∀ t i, MemLp (A t i) ∞ (volume : Measure Space))
    (hAc : ∀ i, ContinuousOn (fun t => spatialCoefficientL2 (hm t i)) (Icc 0 T))
    (hA : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ 1 (A t i))
    {D : Fin 3 → ℝ} (hD : ∀ i, 0 ≤ D i)
    (hAD : ∀ t ∈ Icc 0 T, ∀ i x, ‖fderiv ℝ (A t i) x‖ ≤ D i)
    (hSym : ∀ t ∈ Icc 0 T, ∀ i, ∀ᵐ x ∂(volume : Measure Space), ∀ u v : K, ⟪u,A t i x v⟫ = ⟪A t i x u,v⟫)
    (B : ℝ → L² →L[ℝ] L²) {b : ℝ} (hb : 0 ≤ b)
    (hBc : ContinuousOn B (Icc 0 T)) (hB : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ b)
    {F : ℝ → L²} (hF : ContinuousOn F (Icc 0 T)) (x : L²) :
    let J := (spatialMollifier n).comp W.starProjection
    let C := (∑ i : Fin 3, (D i * ‖axis i‖) / 2) + b
    ∃ u : ℝ → L², u 0 = J x ∧ (∀ t ∈ Icc 0 T, u t ∈ W) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u
        (spatialRegularisedGenerator n W (fun i => spatialCoefficientL2 (hm t i)) (B t) (u t) + J (F t)) t) ∧
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ Real.exp (C*t) * (‖x‖ + ∫ s in 0..t, Real.exp (-(C*s)) * ‖F s‖)) := by
  intro J C
  let P := W.starProjection
  let R (t : ℝ) := spatialRegularisedGenerator n W (fun i => spatialCoefficientL2 (hm t i)) (B t)
  have hR : ContinuousOn R (Icc 0 T) := spatialRegularisedGenerator_continuousOn n W
    (fun t i => spatialCoefficientL2 (hm t i)) B hAc hBc
  have hJF : ContinuousOn (fun t => J (F t)) (Icc 0 T) := J.continuous.comp_continuousOn hF
  obtain ⟨u,hU₀,hU,hUniq⟩ := exists_boundedSlabEvolution hT R (fun t => J (F t)) hR hJF (J x)
  have hPP (z : L²) : P (P z) = P z :=
    W.starProjection_eq_self_iff.2 (W.starProjection_apply_mem z)
  have hPJ (z : L²) : P (J z) = J z :=
    W.starProjection_eq_self_iff.2 (projectedSpatialMollifier_mem n W hW z)
  have hRPre (t : ℝ) (z : L²) : R t (P z) = R t z := by
    change J ((∑ i : Fin 3, spatialCoefficientL2 (hm t i) (spatialMollifierDerivative n (axis i) (P (P z)))) +
      B t (spatialMollifier n (P (P z)))) =
        J ((∑ i : Fin 3, spatialCoefficientL2 (hm t i) (spatialMollifierDerivative n (axis i) (P z))) +
          B t (spatialMollifier n (P z)))
    simp only [hPP]
  have hRPost (t : ℝ) (z : L²) : P (R t z) = R t z := by
    unfold R spatialRegularisedGenerator
    exact hPJ _
  have hCon : ∀ t ∈ Icc 0 T, u t ∈ W := by
    have hEq := hUniq (fun t => P (u t)) (by rw [hU₀,hPJ]) (fun t ht => by
      have hdt := P.hasFDerivAt.comp_hasDerivAt t (hU t ht)
      simpa only [Function.comp_def,map_add,hRPost,hPJ,hRPre] using hdt)
    exact fun t ht => W.starProjection_eq_self_iff.1 (hEq ht)
  have hC : 0 ≤ C :=
    add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hD i) (norm_nonneg _)) (by norm_num)) hb
  have hJnorm (z : L²) : ‖J z‖ ≤ ‖z‖ := projectedSpatialMollifier_norm_apply_le n W z
  have hEn := norm_le_of_evolution_quadratic_bound hT hC hU hJF
    (fun t ht => spatialRegularisedGenerator_quadratic_bound n W hW (hm t) (hA t ht)
      hD (hAD t ht) (hSym t ht) (B t) hb (hB t ht))
  refine ⟨u,hU₀,hCon,hU,fun t ht => (hEn t ht).trans ?_⟩
  rw [hU₀]
  apply mul_le_mul_of_nonneg_left (add_le_add (hJnorm x) ?_) (Real.exp_pos _).le
  have hs : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
  have he : Continuous (fun s : ℝ => Real.exp (-(C*s))) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id').neg)
  apply intervalIntegral.integral_mono_on ht.1
    ((he.continuousOn.mul hJF.norm).mono hs).intervalIntegrable
    ((he.continuousOn.mul hF.norm).mono hs).intervalIntegrable
  exact fun s _ => mul_le_mul_of_nonneg_left (hJnorm (F s)) (Real.exp_pos _).le

end ChaplyginBlowup
