import ChaplyginBlowup.SoundProfileMeanWeightedPointwise
import ChaplyginBlowup.CoordinateJetNorm

/-! The actual mean supplies the first time and space pointwise bounds
with the same original spatial weight. Sobolev embedding uses two extra
space derivatives after the indicated time derivative. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight Ray

set_option maxHeartbeats 8500000 in
theorem ClosedSoundProfilePrefix.mean_lowTimeSpace_weightedJets :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
      {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
      (hT : 0 < T) (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R),
      ∀ i ∈ Finset.Icc 2 N, ∀ (t : Icc (0:ℝ) T) (j n : ℕ), j ≤ 1 → n ≤ 1 → ∀ x : Space,
        conjugatingWeight a R x*‖iteratedFDeriv ℝ n (profileSlabTimeSlice T (P.mean i) j t) x‖ ≤
          C₀*P.meanCap i j*weight (n+j+2) P.A P.r := by
  obtain ⟨C,hC,emb⟩ := exists_weightedSpatialWord_pointwise_le_of_orderedWordL2 (E := AcousticFibre)
  let L := soundFibreEquiv.symm.toContinuousLinearMap
  let B := (Real.sqrt (2*Real.pi))⁻¹
  let W := weight 3 33 1
  have hB : 0 < B := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hW : 0 < W := by dsimp only [W,weight]; positivity
  let C₀ := 3*(1+‖L‖)*C*B*W
  refine ⟨C₀,by dsimp only [C₀]; positivity,?_⟩
  intro T a R N X normal K old φ amp lead P hT ha hR i hi t j n hj hn x
  let χ := conjugatingWeight a R
  let s := profileSlabTimeSlice T (P.mean i) j t
  let cap := P.meanCap i j
  let H := B*cap*weight (n+j+2) P.A P.r
  have hCap : 0 ≤ cap := (P.caps_nonneg i j).1
  have hr := zero_le_one.trans P.radius_one_le
  have hH : 0 ≤ H := by dsimp only [H,weight]; positivity
  by_cases hTop : i=N
  · have hZero : s = (fun _ : Space => (0:SoundState)) := by
      subst i
      funext y
      interval_cases j <;> simp [s,profileSlabTimeSlice,P.mean_incoming_zero,iteratedDerivWithin_one]
    change χ x*‖iteratedFDeriv ℝ n s x‖ ≤ C₀*cap*weight (n+j+2) P.A P.r
    simp only [hZero,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    dsimp only [C₀,weight]
    positivity
  · have hOld : i ∈ Finset.Icc 1 (N-1) := by
      obtain ⟨hi₁,hiN⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hjGrade : j ≤ finiteProfileTimeGrade N i := by unfold finiteProfileTimeGrade; omega
    have hSmooth := P.mean_smooth i hOld
    let g (y : Space) := soundFibreEquiv (s y)
    have hs : ContDiff ℝ ∞ s := profileSlabTimeSlice_contDiff hT hSmooth j t
    have hg : ContDiff ℝ ∞ g := soundFibreEquiv.contDiff.comp hs
    have hBase (m : ℕ) (hm : m ≤ n+2) :
        let u (y : Space) := orderedWordJet axis g y m
        MemLp u 2 (densityMeasure (fun y => (χ y)^2)) ∧
          lpNorm u 2 (densityMeasure (fun y => (χ y)^2)) ≤ H*weight m 0 1 := by
      intro u
      have hCylinder := P.mean_bounds i hOld t j hjGrade m
      obtain ⟨hMem,hNorm⟩ := profileMean_physicalTimeArray_of_cylinder (a := a) (R := R)
        hT (P.mean i) hSmooth j m t (by simpa only [inv_one] using hCylinder.1)
      have hm' : m+j ≤ n+j+2 := by omega
      have hWt := weight_mono_order P.exponent_nonneg P.radius_one_le hm'
      have hMul : B*(cap*weight (m+j) P.A P.r) ≤ H := by
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWt hCap) hB.le).trans_eq (by dsimp only [H]; ring)
      have hOne : 1 ≤ weight m 0 1 := by
        have h := weight_mono_order (a := 0) (r := 1) le_rfl le_rfl (Nat.zero_le m)
        simpa only [weight,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,zero_mul,Real.exp_zero] using h
      refine ⟨hMem,?_⟩
      change lpNorm (fun y => orderedWordJet axis g y m) 2 (densityMeasure (fun y => (χ y)^2)) ≤ _
      rw [hNorm]
      exact ((mul_le_mul_of_nonneg_left (by simpa only [inv_one] using hCylinder.2.1) hB.le).trans hMul).trans
        (le_mul_of_one_le_right hH hOne)
    have hWord (w : Fin n → Fin 3) : χ x*‖orderedDerivative ((List.ofFn w).map axis) g x‖ ≤ C*H*W := by
      have h := emb ha hR (A := 0) (r := 1) le_rfl le_rfl hH hg (List.ofFn w)
        (fun m hm => hBase m (by simpa only [List.length_ofFn] using hm)) x
      have hw : weight ((List.ofFn w).length+2) (max 0 33) 1 ≤ W := by
        rw [List.length_ofFn,max_eq_right (by norm_num : (0:ℝ) ≤ 33)]
        exact weight_mono_order (by norm_num) le_rfl (by omega)
      exact h.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hC.le hH))
    have hχ := (conjugatingWeight_pos a R x).le
    have hDer : χ x*‖iteratedFDeriv ℝ n g x‖ ≤ 3*(C*H*W) := by
      calc
        _ ≤ χ x*(∑ w : Fin n → Fin 3, ‖orderedDerivative ((List.ofFn w).map axis) g x‖) :=
          mul_le_mul_of_nonneg_left (Sobolev.norm_iteratedFDeriv_le_sum_coordinateJets hg n x) hχ
        _ = ∑ w : Fin n → Fin 3, χ x*‖orderedDerivative ((List.ofFn w).map axis) g x‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ _w : Fin n → Fin 3, C*H*W := Finset.sum_le_sum fun w _ => hWord w
        _ = (3:ℝ)^n*(C*H*W) := by simp [Fintype.card_pi]
        _ ≤ _ := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn).trans_eq (pow_one _))
          (mul_nonneg (mul_nonneg hC.le hH) hW.le)
    have hEq : s = L ∘ g := by
      funext y
      simp only [Function.comp_apply,L,g,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    have hLeft : ‖iteratedFDeriv ℝ n s x‖ ≤ (1+‖L‖)*‖iteratedFDeriv ℝ n g x‖ := by
      rw [hEq]
      exact (L.norm_iteratedFDeriv_comp_left hg.contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    change χ x*‖iteratedFDeriv ℝ n s x‖ ≤ _
    calc
      _ ≤ (1+‖L‖)*(χ x*‖iteratedFDeriv ℝ n g x‖) := (mul_le_mul_of_nonneg_left hLeft hχ).trans_eq (by ring)
      _ ≤ (1+‖L‖)*(3*(C*H*W)) := mul_le_mul_of_nonneg_left hDer (by positivity)
      _ = _ := by dsimp only [C₀,H,cap]; ring

end ChaplyginBlowup.Acoustic
