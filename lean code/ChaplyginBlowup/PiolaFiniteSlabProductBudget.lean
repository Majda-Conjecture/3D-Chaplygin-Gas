import ChaplyginBlowup.PiolaFixedSobolevBudget
import ChaplyginBlowup.PiolaFiniteFixedOrderBudget
import ChaplyginBlowup.OrderedDerivativeSums

/-! A space-time Sobolev estimate for the matrix products in the
right hand sides of the fixed projected equation. Keep the high
matrix norm on the fixed low norm of the actual source. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 11500000 in
theorem exists_tame_finitePiolaSlabProduct_Sobolev_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {b m n : ℕ}, 4 ≤ b → b ≤ m → m ≤ n →
    ∀ (A A₀ : List Space → SpaceTime → Space →L[ℝ] Space)
      (hA : FinitePiolaSpatialCoefficients T n A)
      (hBase : ∀ l : List Space, l.length ≤ b → MemLp (A l) ∞ (labelSlabMeasure T))
      (U : List Space → spaceFirstL2 T),
    HasSpatialWeakDerivativesTo n U →
    let M := piolaSlabMultiplierTo b hBase
    let W := piolaOrderedProduct A U
    ∀ {B₀ B₁ S : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ S →
    (∀ I : List (Fin 3), I.length ≤ b → ‖M (I.map axis)‖ ≤ S) →
    (∀ᵐ t ∂timeMeasure T,
      let a (l : List Space) (x : Space) := spatialOperatorEntries (A₀ l (t,x))
      (∀ l ≠ [], ∀ x, A₀ l (t,x) = A l (t,x)) ∧
      (∀ l, ContDiff ℝ ∞ (a l)) ∧
      (∀ l e x, fderiv ℝ (a l) x e = a (e::l) x) ∧
      (∀ l : List Space, l.length ≤ m → MemLp (a l) 2 (volume : Measure Space)) ∧
      (∀ I : List (Fin 3), I.length ≤ b → lpNorm (a (I.map axis)) 2 volume ≤ B₀) ∧
      ∀ I : List (Fin 3), I.length ≤ m → lpNorm (a (I.map axis)) 2 volume ≤ B₁) →
    let L₀ := labelTimeSobolevNorm U b
    let L₁ := labelTimeSobolevNorm U m
    let R₀ := (1+(2:ℝ)^b)*S*L₀
    let R₁ := R₀+S*L₁+C*(2:ℝ)^m*(B₁*((3:ℝ)^(b+1)*L₀)+B₀*((3:ℝ)^m*L₁))
    labelTimeSobolevNorm W b ≤ (2:ℝ)^b*R₀ ∧ labelTimeSobolevNorm W m ≤ (2:ℝ)^m*R₁ := by
  obtain ⟨C,hC,hTame⟩ := exists_tame_finitePiolaCommutator_norm_of_predecessor
  refine ⟨C,hC,?_⟩
  intro T b m n hb hbm hmn A A₀ hA hBaseMem U hU M W B₀ B₁ S hB₀ hB₁ hS hSup hCoeff L₀ L₁ R₀ R₁
  have hL₀ : 0 ≤ L₀ := labelTimeSobolevNorm_nonneg U b
  have hL₁ : 0 ≤ L₁ := labelTimeSobolevNorm_nonneg U m
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  have hEq (l : List Space) :
      W l = M [] (U l)+spatialProductCommutator (fun j => piolaSlabProduct (A j)) U l := by
    have h := sum_derivativePartitions_principalTerm l (fun p q => piolaSlabProduct (A p) (U q))
    change W l = piolaSlabProduct (A []) (U l)+spatialProductCommutator (fun j =>
      piolaSlabProduct (A j)) U l at h
    have hA₀ := hBaseMem [] (Nat.zero_le _)
    rw [piolaSlabProduct_eq_of_memLp (slabProductMemLp_of_bounded hA₀ (U l)),
      slabProduct_eq_bounded hA₀] at h
    have hm : ([] : List Space).length ≤ b := Nat.zero_le b
    simpa only [M,piolaSlabMultiplierTo,dif_pos hm] using h
  have hLeading {k : ℕ} (i : Fin k → Fin 3) {a : ℕ} (hk : k ≤ a) :
      ‖M [] (U ((List.ofFn i).map axis))‖ ≤ S*labelTimeSobolevNorm U a :=
    ((M []).le_opNorm _).trans (mul_le_mul (hSup [] (Nat.zero_le _))
      ((norm_weakWord_le_maximum U i).trans (spatialWordMaximum_le_labelTimeSobolevNorm U hk))
      (norm_nonneg _) hS)
  have hBase {k : ℕ} (hk : k ≤ b) (i : Fin k → Fin 3) : ‖W ((List.ofFn i).map axis)‖ ≤ R₀ := by
    let I := List.ofFn i
    have hI : I.length = k := List.length_ofFn
    have hComm := norm_spatialWeakCommutator_le_of_operatorBound M U I hS hL₀
      (fun K _ hK => hSup K (hK.trans (hI.symm ▸ hk)))
      (fun j hj => spatialWordMaximum_le_labelTimeSobolevNorm U (hj.le.trans (hI.symm ▸ hk)))
    have hComm' : ‖spatialWeakCommutator M U (I.map axis)‖ ≤ (2:ℝ)^b*S*L₀ :=
      hComm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hI.symm ▸ hk)) hS) hL₀)
    have hl : (I.map axis).length ≤ b := by simpa only [List.length_map,hI] using hk
    rw [hEq,spatialProductCommutator_eq_bounded hBaseMem U (I.map axis) hl]
    exact (norm_add_le _ _).trans ((add_le_add (hLeading i hk) hComm').trans_eq
      (by dsimp only [R₀]; ring))
  refine ⟨labelTimeSobolevNorm_le_of_wordMaximum W b hR₀ ?_,
    labelTimeSobolevNorm_le_of_wordMaximum W m hR₁ ?_⟩
  · intro k hk
    apply sup'_le
    intro i _
    exact hBase hk i
  intro k hk
  apply sup'_le
  intro i _
  rcases le_or_gt k b with hkb | hbk
  · refine (hBase hkb i).trans ?_
    dsimp only [R₁]
    exact (le_add_of_nonneg_right (mul_nonneg hS hL₁)).trans
      (le_add_of_nonneg_right (by positivity))
  let I := List.ofFn i
  have hI : I.length = k := List.length_ofFn
  have hPrev : HasSpatialWeakDerivativesTo (I.length-1) U := fun l e hl =>
    hU l e (hl.trans_le (by omega))
  have hComm := hTame n I b (hI.symm ▸ hk.trans hmn) hb (hI.symm ▸ hbk) A A₀ hA U hPrev hB₀ hB₁
    (hCoeff.mono fun _ ⟨hSame,hSmooth,hDer,hLp,hL,hH⟩ =>
      ⟨hSame,hSmooth,hDer,fun l hl => hLp l (hl.trans (hI.symm ▸ hk)),hL,
        fun J hJ => hH J (hJ.trans (hI.symm ▸ hk))⟩)
  have hLow := norm_spatialWordTimeControl_le_of_wordMaximum U b hL₀
    (fun _ h => spatialWordMaximum_le_labelTimeSobolevNorm U h)
  have hHigh := norm_spatialWordTimeControl_le_of_wordMaximum U (k-1) hL₁
    (fun _ h => spatialWordMaximum_le_labelTimeSobolevNorm U (h.trans ((Nat.sub_le _ _).trans hk)))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hHigh
  have hHigh' := hHigh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk) hL₁)
  have hComm' : ‖spatialProductCommutator (fun j => piolaSlabProduct (A j)) U (I.map axis)‖ ≤
      C*(2:ℝ)^m*(B₁*((3:ℝ)^(b+1)*L₀)+B₀*((3:ℝ)^m*L₁)) := by
    simp only [hI] at hComm
    exact hComm.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) hC.le)
      (add_le_add (mul_le_mul_of_nonneg_left hLow hB₁) (mul_le_mul_of_nonneg_left hHigh' hB₀.le))
      (by positivity) (by positivity))
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add (hLeading i hk) hComm').trans
    (add_le_add (le_add_of_nonneg_left hR₀) le_rfl))

end ChaplyginBlowup.Acoustic
