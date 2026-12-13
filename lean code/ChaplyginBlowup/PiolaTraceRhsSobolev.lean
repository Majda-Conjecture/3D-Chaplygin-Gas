import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! The integrable part of the kinetic trace uses the same L²
solution and its fixed-order estimate. In particular, the high
drift coefficient multiplies only the fixed low Sobolev norm. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 7500000 in
/-- Through the fixed base order, a uniform bound on the drift
multipliers controls every differentiated right hand side. -/
theorem piolaTraceRhs_le_of_operatorBound {T D : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (b : ℕ)
    (p d₁ : List Space → spaceFirstL2 T) (Q : List Space → Trace T SpatialL2)
    (N : spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
    (M : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
    (hM : ∀ I : List (Fin 3), I ≠ [] → I.length ≤ b → ‖M (I.map axis)‖ ≤ D) :
    let L := labelTimeSobolevNorm p b
    let R := (2:ℝ)^b*D*L
    let E := 2*(‖spatialSobolevTraceSize Q b‖+Real.sqrt T*(labelTimeSobolevNorm d₁ b+R+‖M []‖*L))+
      (T⁻¹*Real.sqrt T)*(‖N‖*L)
    ∀ I : List (Fin 3), I.length ≤ b →
      let l := I.map axis
      2*(‖Q l‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+‖M []‖*‖p l‖))+
        (T⁻¹*Real.sqrt T)*(‖N‖*‖p l‖) ≤ E := by
  intro L R E I hI l
  have hL := labelTimeSobolevNorm_nonneg p b
  have hComm : ‖spatialWeakCommutator M p l‖ ≤ R :=
    (norm_spatialWeakCommutator_le_of_operatorBound M p I hD hL
      (fun J hne hJ => hM J hne (hJ.trans hI))
      (fun j hj => spatialWordMaximum_le_labelTimeSobolevNorm p (hj.le.trans hI))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hI) hD) hL)
  have hp₁ : ‖p l‖ ≤ L := by
    simpa only [l,List.ofFn_get] using ((norm_weakWord_le_maximum p I.get).trans
      (spatialWordMaximum_le_labelTimeSobolevNorm p hI))
  have hd₁ : ‖d₁ l‖ ≤ labelTimeSobolevNorm d₁ b := by
    simpa only [l,List.ofFn_get] using ((norm_weakWord_le_maximum d₁ I.get).trans
      (spatialWordMaximum_le_labelTimeSobolevNorm d₁ hI))
  have hQ : ‖Q l‖ ≤ ‖spatialSobolevTraceSize Q b‖ := by
    simpa only [l,List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize Q hI I.get
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hQ (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hd₁ hComm) (mul_le_mul_of_nonneg_left hp₁ (norm_nonneg _)))
    (Real.sqrt_nonneg _))) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp₁ (norm_nonneg _)) (by positivity))

set_option maxHeartbeats 10500000 in
theorem exists_piolaTraceRhs_Sobolev_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 < T) {b m n : ℕ}, 4 ≤ b → b < m → m ≤ n →
    ∀ (D D₀ : List Space → SpaceTime → Space →L[ℝ] Space)
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
      (p d₁ : List Space → spaceFirstL2 T) (hp : HasSpatialWeakDerivativesTo n p)
      (Q : List Space → Trace T SpatialL2) (N : spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
      {B₀ B₁ : ℝ}, 0 < B₀ → 0 ≤ B₁ →
    (∀ᵐ t ∂timeMeasure T,
      let a (j : List Space) (x : Space) := spatialOperatorEntries (D₀ j (t,x))
      (∀ j ≠ [], ∀ x, D₀ j (t,x) = D j (t,x)) ∧
      (∀ j, ContDiff ℝ ∞ (a j)) ∧
      (∀ j e x, fderiv ℝ (a j) x e = a (e::j) x) ∧
      (∀ j : List Space, j.length ≤ m → MemLp (a j) 2 (volume : Measure Space)) ∧
      (∀ J : List (Fin 3), J.length ≤ b → lpNorm (a (J.map axis)) 2 volume ≤ B₀) ∧
      ∀ J : List (Fin 3), J.length ≤ m → lpNorm (a (J.map axis)) 2 volume ≤ B₁) →
    let M := piolaSlabMultiplierTo n hD
    let L := labelTimeSobolevNorm p
    let R := C*(2:ℝ)^m*(B₁*((3:ℝ)^(b+1)*L b)+B₀*((3:ℝ)^m*L m))
    let E := 2*(‖spatialSobolevTraceSize Q m‖+Real.sqrt T*(
        labelTimeSobolevNorm d₁ m+R+‖M []‖*L m))+
      (T⁻¹*Real.sqrt T)*(‖N‖*L m)
    ∀ {k : ℕ}, b < k → k ≤ m → ∀ i : Fin k → Fin 3,
      let l := (List.ofFn i).map axis
      2*(‖Q l‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+‖M []‖*‖p l‖))+
        (T⁻¹*Real.sqrt T)*(‖N‖*‖p l‖) ≤ E := by
  obtain ⟨C,hC,hComm⟩ := exists_tame_piola_multiplierCommutator_norm
  refine ⟨C,hC,?_⟩
  intro T hT b m n hb hbm hmn D D₀ hD p d₁ hp Q N B₀ B₁ hB₀ hB₁ hCoeff M L R E k hbk hkm i l
  let I := List.ofFn i
  have hI : I.length = k := List.length_ofFn
  have hComm₀ : ‖spatialWeakCommutator M p l‖ ≤ C*(2:ℝ)^k*
      (B₁*‖spatialWordTimeControl p b‖+B₀*‖spatialWordTimeControl p (k-1)‖) := by
    have h := hComm n I b (hI.symm ▸ hkm.trans hmn) hb (hI.symm ▸ hbk) D D₀ hD p hp hB₀ hB₁
      (hCoeff.mono fun _ ⟨hD₀,hS,hDer,hLp,hLow,hHigh⟩ =>
        ⟨hD₀,hS,hDer,fun J hJ => hLp J (hJ.trans (hI.symm ▸ hkm)),hLow,
          fun J hJ => hHigh J (hJ.trans (hI.symm ▸ hkm))⟩)
    simpa only [hI,I,l,M] using h
  have hLo := norm_spatialWordTimeControl_le_of_wordMaximum p b (labelTimeSobolevNorm_nonneg p b)
    (fun _ hk => spatialWordMaximum_le_labelTimeSobolevNorm p hk)
  have hHi := norm_spatialWordTimeControl_le_of_wordMaximum p (k-1) (labelTimeSobolevNorm_nonneg p m)
    (fun _ hj => spatialWordMaximum_le_labelTimeSobolevNorm p ((hj.trans (Nat.sub_le k 1)).trans hkm))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hHi
  have hHi' := hHi.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hkm) (labelTimeSobolevNorm_nonneg p m))
  have hComm₁ : ‖spatialWeakCommutator M p l‖ ≤ R := hComm₀.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hkm) hC.le)
    (add_le_add (mul_le_mul_of_nonneg_left hLo hB₁) (mul_le_mul_of_nonneg_left hHi' hB₀.le))
    (by positivity) (by positivity))
  have hp₁ : ‖p l‖ ≤ L m := (norm_weakWord_le_maximum p i).trans
    (spatialWordMaximum_le_labelTimeSobolevNorm p hkm)
  have hd₁ : ‖d₁ l‖ ≤ labelTimeSobolevNorm d₁ m := (norm_weakWord_le_maximum d₁ i).trans
    (spatialWordMaximum_le_labelTimeSobolevNorm d₁ hkm)
  have hQ := norm_coordinate_traceWord_le_sobolevTraceSize Q (m := m) hkm i
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add hQ (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hd₁ hComm₁) (mul_le_mul_of_nonneg_left hp₁ (norm_nonneg _)))
      (Real.sqrt_nonneg _))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp₁ (norm_nonneg _))
      (by positivity)

end ChaplyginBlowup.Acoustic
