import ChaplyginBlowup.ConjugatingWeightReciprocalDerivatives
import ChaplyginBlowup.ConjugatingLogGradientSobolevTrace
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The reciprocal weight acts on the actual continuous Sobolev trace.
It costs no derivative of the field it multiplies. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
theorem conjugatingWeight_reciprocal_ordered_spatiallyBounded
    {a R : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (l : List Space) :
    ∃ B : ℝ, ∀ x, ‖orderedDerivative l (fun y => (conjugatingWeight a R y)⁻¹) x‖ ≤ B := by
  let f (x : Space) := (conjugatingWeight a R x)⁻¹
  have hf : ContDiff ℝ ∞ f := (conjugatingWeight_contDiff a R).inv
    (fun x => (conjugatingWeight_pos a R x).ne')
  let B := (3:ℝ)^l.length*(2:ℝ)^(4*(l.length+1)^3)
  refine ⟨B*(∏ i : Fin l.length, ‖l.get i‖),fun x => ?_⟩
  have hEval : ‖orderedDerivative l f x‖ ≤
      ‖iteratedFDeriv ℝ l.length f x‖*(∏ i : Fin l.length, ‖l.get i‖) := by
    simpa only [iteratedFDeriv_apply_directionWord l.length l.get hf x,List.ofFn_get] using
      (iteratedFDeriv ℝ l.length f x).le_opNorm l.get
  refine hEval.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  calc
    _ ≤ ∑ w : Fin l.length → Fin 3, ‖orderedDerivative ((List.ofFn w).map axis) f x‖ :=
      norm_iteratedFDeriv_le_sum_coordinateWord l.length hf x
    _ ≤ ∑ _w : Fin l.length → Fin 3, (2:ℝ)^(4*(l.length+1)^3) :=
      Finset.sum_le_sum fun w _ => norm_orderedDerivative_conjugatingWeight_reciprocal_le
        ha ha' hR _ _ (by simp) x
    _ = B := by simp only [B,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

set_option maxHeartbeats 21000000 in
theorem exists_conjugatingWeight_reciprocal_sobolevTrace
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {T a R : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t)) :
    ∃ W : List Space → Trace T (HilbertSpatialL2 K),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => W w t)) ∧
      (∀ t : Icc (0:ℝ) T, (W [] t : Space → K) =ᵐ[volume]
        fun x => (conjugatingWeight a R x)⁻¹ • U [] t x) ∧
      ∀ n, ‖spatialSobolevTraceSize W n‖ ≤
        (2:ℝ)^(2*n)*(2:ℝ)^(4*(n+1)^3)*‖spatialSobolevTraceSize U n‖ := by
  let f (x : Space) := (conjugatingWeight a R x)⁻¹
  have hf : ContDiff ℝ ∞ f := (conjugatingWeight_contDiff a R).inv
    (fun x => (conjugatingWeight_pos a R x).ne')
  let C : ℝ →L[ℝ] K →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (ContinuousLinearMap.id ℝ K)
  let A (_ : Icc (0:ℝ) T) (x : Space) := C (f x)
  have hA (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (A t) := C.contDiff.comp hf
  have hWord (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n A :=
    (HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent f hf (fun l _ => conjugatingWeight_reciprocal_ordered_spatiallyBounded ha ha' hR l)).map C (fun _ => hf)
  obtain ⟨W,hW₀,hWs⟩ := exists_spatialMultiplierTraceProduct_of_boundedWords hT A hA hWord U hU
  refine ⟨W,hWs,hW₀,?_⟩
  intro n
  let B := (2:ℝ)^(4*(n+1)^3)
  have hCap (w : List (Fin 3)) (hw : w.length ≤ n) (t : Icc (0:ℝ) T) (x : Space) :
      ‖orderedDerivative (w.map axis) (A t) x‖ ≤ B := by
    have hMap : orderedDerivative (w.map axis) (A t) x = C (orderedDerivative (w.map axis) f x) :=
      orderedDerivative_map isOpen_univ (w.map axis) C hf.contDiffOn (mem_univ x)
    rw [hMap,show ∀ (y : ℝ), C y = y • ContinuousLinearMap.id ℝ K from fun _ => rfl,norm_smul]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := K))
      (norm_nonneg _)).trans ?_
    rw [mul_one]
    exact norm_orderedDerivative_conjugatingWeight_reciprocal_le ha ha' hR n w hw x
  exact norm_spatialSobolevTraceSize_le_of_fixedMultiplier A hA (hWord n) (by positivity) hCap
    U W (hU n) (hWs n) hW₀

end ChaplyginBlowup.Acoustic
