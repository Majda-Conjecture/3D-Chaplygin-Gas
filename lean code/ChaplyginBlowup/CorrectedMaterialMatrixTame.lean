import ChaplyginBlowup.CorrectedMaterialMatrixOrder
import ChaplyginBlowup.PhysicalMassProjection
import ChaplyginBlowup.JacobiMaterialMatrixProduct
import ChaplyginBlowup.CorrectedMaterialSobolevSum

/-! The two Sobolev endpoints for each actual physical matrix in Dz, evaluated
in the original background norm and the source norms of the same field. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 3900000 in
theorem exists_correctedMaterial_matrix_tame_bound (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ}, 2 ≤ P → |a| ≤ 2 → 1 ≤ R → ∀ m, b ≤ m →
    ∀ (v : SpaceTime → Space) (c γ : SpaceTime → ℝ)
      (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (k : CorrectedVelocityMatrix) (X Y : TimeL2 T SpatialL2) {l h : ℝ},
    HasSlabSobolevBounds b m X l h →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Y t x = k.field a R v γ (t,x) (X t x)) →
    HasSlabSobolevBounds b m Y (P^d*l) ((P^d*(correctedMatrixOrder m)^2)*(h+B m*l)) := by
  obtain ⟨C,hC,hProd⟩ := exists_materialMatrix_slab_product_bounds
  obtain ⟨D,hD,hCoeff⟩ := exists_correctedMaterial_matrix_word_bounds
  let F := C*D
  let J := correctedMatrixOrder
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (2*F*(J b)^2) (by norm_num : (1:ℝ)<2)
  refine ⟨s+a₀,?_⟩
  intro T P a R hP ha hR m hbm v c γ U G E hU hG hU₀ hG₀ hv hc hγ B hBase k X Y l h hX hY
  obtain ⟨V,hV₀,hV,hl,hh⟩ := hX
  let K (j : ℕ) := D * J j
  have hJ (j : ℕ) : 1 ≤ J j := correctedMatrixOrder_one_le j
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hF : 0 < F := mul_pos hC hD
  have hB (j : ℕ) : 1 ≤ B j := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize U (j+2)),
      norm_nonneg (spatialSobolevTraceSize G (j+1)),norm_nonneg (spatialSobolevTraceSize E j)]
  have hBl : B b ≤ P^a₀ := ((weightedInverseBackgroundSobolevNorm_monotone U G E (by omega : b ≤ b+2)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (hB (b+2))) (one_le_pow₀ (by norm_num)))).trans hBase
  have hCst : 2*F*(J b)^2 ≤ P^s := hs.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hFs : F ≤ P^s := (le_trans (by nlinarith only [hF] : F ≤ 2*F)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hJ b)))).trans hCst
  have hK₀ (j : ℕ) : 0 < K j := mul_pos hD (zero_lt_one.trans_le (hJ j))
  let N (j : ℕ) := K j * B j
  have hNc (j : ℕ) (hbj : b ≤ j) (hjm : j ≤ m) (t : Icc (0:ℝ) T) := hCoeff
    (a := a) (R := R) (zero_lt_one.trans_le hR) j v c γ U G E
    (fun t l e hn => hU t l e (hn.trans_le ((Nat.add_le_add_right hjm 2).trans (le_max_left _ _))))
    (fun t l e hn => hG t l e (hn.trans_le ((Nat.add_le_add_right hjm 1).trans (le_max_left _ _))))
    hU₀ hG₀ hv hc hγ t k
  have hCap (j : ℕ) (hbj : b ≤ j) (hjm : j ≤ m) (t : Icc (0:ℝ) T)
      (i : List (Fin 3)) (hi : i.length ≤ j) :
      let A := fun x : Space => k.field a R v γ (t,x)
      let u := orderedDerivative (i.map axis) (spatialOperatorEntries ∘ A)
      MemLp u 2 (volume : Measure Space) ∧ lpNorm u 2 volume ≤ N j := by
    intro A u
    obtain ⟨hm,hn⟩ := (hNc j hbj hjm t).2 i hi
    have hfac := (correctedMatrix_prefactors ha hR j (hb.trans hbj)).1
    refine ⟨hm,hn.trans ?_⟩
    dsimp only [N,K]
    calc
      _ = (D*((1+(2:ℝ)^j*(|a| *(max 1 (R⁻¹))^(j+1)*(2:ℝ)^((j+1)^2)))*(3:ℝ)^(j+1)))*B j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hD.le) (zero_le_one.trans (hB j))
  have hProjY : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      Y t x = k.field a R v γ (t,x) ((slabSpatialSlices T).symm (V []) t x) := by
    rw [hV₀,LinearIsometryEquiv.symm_apply_apply]
    exact hY
  obtain ⟨W,hW₀,hW,hL,hH⟩ := hProd hb hbm (k.field a R v γ) V Y
    (mul_pos (hK₀ b) (zero_lt_one.trans_le (hB b))) (mul_nonneg (hK₀ m).le (zero_le_one.trans (hB m)))
    hV hProjY ((ae_timeInterior T).mono fun t ht =>
      let t' : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
      ⟨(hNc m hbm le_rfl t').1,fun i hi => (hCap m hbm le_rfl t' i hi).1,
        fun i hi => (hCap b le_rfl hbm t' i hi).2,fun i hi => (hCap m hbm le_rfl t' i hi).2⟩)
  have pref (j : ℕ) (hj : b ≤ j) :
      (2:ℝ)^j*((2:ℝ)^j*C)*(3:ℝ)^(j+1) ≤ C*J j := by
    calc
      _ = C*((2:ℝ)^j*2^j*3^(j+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (correctedMatrix_prefactors ha hR j (hb.trans hj)).2 hC.le
  have hvL := labelTimeSobolevNorm_nonneg V b
  have hvH := labelTimeSobolevNorm_nonneg V m
  have hlow : C*J b*(2*N b) ≤ P^(s+a₀) := by
    calc
      _ = (2*F*(J b)^2)*B b := by dsimp only [N,K,F]; ring
      _ ≤ P^s*P^a₀ := mul_le_mul hCst hBl (zero_le_one.trans (hB b)) (pow_nonneg hP₀ _)
      _ = _ := (pow_add _ _ _).symm
  have hfactor : F ≤ P^(s+a₀) := hFs.trans (pow_le_pow_right₀ hP₁ (by omega))
  have hfactorB : F*B b ≤ P^(s+a₀) := by
    rw [pow_add]
    exact mul_le_mul hFs hBl (zero_le_one.trans (hB b)) (pow_nonneg hP₀ _)
  have hJm := correctedMatrixOrder_mono hbm
  have hWall : C*J m*(K m*B m) ≤ (P^(s+a₀)*(J m)^2)*B m := by
    calc
      _ = (F*(J m)^2)*B m := by dsimp only [F,K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)) (zero_le_one.trans (hB m))
  have hFixed : C*J m*N b ≤ P^(s+a₀)*(J m)^2 := by
    calc
      _ = (F*B b)*(J b*J m) := by dsimp only [F,K,N]; ring
      _ ≤ P^(s+a₀)*(J m*J m) := mul_le_mul hfactorB (mul_le_mul_of_nonneg_right hJm (zero_le_one.trans (hJ m)))
        (mul_nonneg (zero_le_one.trans (hJ b)) (zero_le_one.trans (hJ m))) (pow_nonneg hP₀ _)
      _ = _ := by ring
  refine ⟨W,hW₀,hW,hL.trans ?_,hH.trans ?_⟩
  · calc
      _ = (((2:ℝ)^b*(2^b*C)*3^(b+1))*(2*N b))*labelTimeSobolevNorm V b := by ring
      _ ≤ (C*J b*(2*N b))*labelTimeSobolevNorm V b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pref b le_rfl) (mul_nonneg zero_le_two (mul_nonneg (hK₀ b).le (zero_le_one.trans (hB b))))) hvL
      _ ≤ _ := mul_le_mul hlow hl hvL (pow_nonneg hP₀ _)
  · let Z := P^(s+a₀)*(J m)^2
    have hZ : 0 ≤ Z := mul_nonneg (pow_nonneg hP₀ _) (sq_nonneg _)
    calc
      _ = ((2:ℝ)^m*(2^m*C)*3^(m+1))*(N m*labelTimeSobolevNorm V b+N b*labelTimeSobolevNorm V m) := by ring
      _ ≤ (C*J m)*(N m*labelTimeSobolevNorm V b+N b*labelTimeSobolevNorm V m) :=
        mul_le_mul_of_nonneg_right (pref m hbm) (add_nonneg (mul_nonneg (mul_nonneg (hK₀ m).le (zero_le_one.trans (hB m))) hvL)
          (mul_nonneg (mul_nonneg (hK₀ b).le (zero_le_one.trans (hB b))) hvH))
      _ = (C*J m*N b)*labelTimeSobolevNorm V m + (C*J m*N m)*labelTimeSobolevNorm V b := by ring
      _ ≤ Z*h+(Z*B m)*l := add_le_add (mul_le_mul hFixed hh hvH hZ)
        (mul_le_mul hWall hl hvL (mul_nonneg hZ (zero_le_one.trans (hB m))))
      _ = _ := by dsimp only [Z,J]; ring

end ChaplyginBlowup.Acoustic
