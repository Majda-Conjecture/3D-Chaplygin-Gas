import ChaplyginBlowup.PiolaProjectedSpatialBound
import ChaplyginBlowup.SpatialWordTimeControl
import ChaplyginBlowup.PiolaTameMultiplierCommutator

/-! Take the finite spatial word maximum in the differentiated equation.
Both commutators use the actual lower-order derivatives of the same
projected solution. The two sources keep their distinct time factors. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 7600000 in
theorem piola_wordMaximum_le_of_tame_commutators {T κ : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ) {b m n : ℕ} (hm : 0 < m)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (u d₀ d₁ : List Space → spaceFirstL2 T) (K₀ K₁ : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    {U B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hu : ∀ j ≤ m-1, spatialWordMaximum u j ≤ U)
    (hb : ∀ j ≤ b, spatialWordMaximum u j ≤ B) :
    let C (l : List Space) := spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l
    let E (l : List Space) := spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l
    let down := spatialWordTimeControl u (m-1)
    let base := spatialWordTimeControl u b
    (∀ l : List Space, l.length = m →
      κ*‖u l‖ ≤ ‖d₀ l-C l‖+(T/Real.pi)*‖d₁ l-E l‖) →
    (∀ (i : Fin m → Fin 3), let l := (List.ofFn i).map axis
      ‖C l‖ ≤ K₀*‖down‖+K₁*‖base‖ ∧
      ‖E l‖ ≤ K₀*‖down‖+K₁*‖base‖) →
    κ*spatialWordMaximum u m ≤ spatialWordMaximum d₀ m+(T/Real.pi)*spatialWordMaximum d₁ m+
      (1+T/Real.pi)*(K₀*(3:ℝ)^m*U+K₁*(3:ℝ)^(b+1)*B) := by
  intro C E down base hEq hTame
  let S := spatialWordMaximum d₀ m+(T/Real.pi)*spatialWordMaximum d₁ m+
    (1+T/Real.pi)*(K₀*(3:ℝ)^m*U+K₁*(3:ℝ)^(b+1)*B)
  have hTime := norm_spatialWordTimeControl_le_of_wordMaximum u (m-1) hU hu
  have hBase := norm_spatialWordTimeControl_le_of_wordMaximum u b hB hb
  have hDown : ‖down‖ ≤ (3:ℝ)^m*U := by
    have h := Nat.sub_add_cancel (show 1 ≤ m from hm)
    simpa only [down,h] using hTime
  have hK : K₀*‖down‖+K₁*‖base‖ ≤ K₀*(3:ℝ)^m*U+K₁*(3:ℝ)^(b+1)*B := by
    simpa only [mul_assoc] using add_le_add
      (mul_le_mul_of_nonneg_left hDown hK₀) (mul_le_mul_of_nonneg_left hBase hK₁)
  have hRatio : 0 ≤ T/Real.pi := div_nonneg hT Real.pi_pos.le
  have hPoint (i : Fin m → Fin 3) : κ*‖u ((List.ofFn i).map axis)‖ ≤ S := by
    let l := (List.ofFn i).map axis
    have hl : l.length = m := by simp only [l,List.length_map,List.length_ofFn]
    obtain ⟨hC,hE⟩ := hTame i
    have hd₀ := norm_weakWord_le_maximum d₀ i
    have hd₁ := norm_weakWord_le_maximum d₁ i
    calc
      _ ≤ ‖d₀ l-C l‖+(T/Real.pi)*‖d₁ l-E l‖ := hEq l hl
      _ ≤ (‖d₀ l‖+‖C l‖)+(T/Real.pi)*(‖d₁ l‖+‖E l‖) :=
        add_le_add (norm_sub_le _ _) (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hRatio)
      _ ≤ (spatialWordMaximum d₀ m+_)+(T/Real.pi)*(spatialWordMaximum d₁ m+_) :=
        add_le_add (add_le_add hd₀ (hC.trans hK))
          (mul_le_mul_of_nonneg_left (add_le_add hd₁ (hE.trans hK)) hRatio)
      _ = S := by dsimp only [S]; ring
  have hMax : spatialWordMaximum u m ≤ S/κ := by
    apply Finset.sup'_le
    intro i _
    apply (le_div_iff₀ hκ).mpr
    simpa only [mul_comm] using hPoint i
  rw [mul_comm κ]
  exact (le_div_iff₀ hκ).mp hMax

set_option maxHeartbeats 17600000 in
/-- A differentiated fixed projection is controlled by the true
coefficient norms and lower derivatives of the same Jacobi solution. -/
theorem exists_tame_piola_wordMaximum_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) {b m n : ℕ}, 4 ≤ b → b < m → m ≤ n →
    ∀ (G D : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
      (u d₀ d₁ : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo n u),
    ∀ {B₀ B₁ L H : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ L → 0 ≤ H →
    (∀ j ≤ b, spatialWordMaximum u j ≤ L) →
    (∀ j ≤ m-1, spatialWordMaximum u j ≤ H) →
    (∀ C ∈ ({G,D} : Set (List Space → SpaceTime → Space →L[ℝ] Space)),
      ∃ C₀ : List Space → SpaceTime → Space →L[ℝ] Space,
        let a (t : ℝ) (j : List Space) (x : Space) := spatialOperatorEntries (C₀ j (t,x))
        ∀ᵐ t ∂timeMeasure T,
          (∀ j ≠ [], ∀ x, C₀ j (t,x) = C j (t,x)) ∧
          (∀ j, ContDiff ℝ ∞ (a t j)) ∧
          (∀ j (e : Space) x, fderiv ℝ (a t j) x e = a t (e::j) x) ∧
          (∀ j : List Space, j.length ≤ m → MemLp (a t j) 2 (volume : Measure Space)) ∧
          (∀ J : List (Fin 3), J.length ≤ b → lpNorm (a t (J.map axis)) 2 volume ≤ B₀) ∧
          ∀ J : List (Fin 3), J.length ≤ m → lpNorm (a t (J.map axis)) 2 volume ≤ B₁) →
    (∀ l : List Space, l.length = m → κ*‖u l‖ ≤
      ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
      (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖) →
    κ*spatialWordMaximum u m ≤ spatialWordMaximum d₀ m+(T/Real.pi)*spatialWordMaximum d₁ m+
      (1+T/Real.pi)*(K*(2:ℝ)^m*B₀*(3:ℝ)^m*H+K*(2:ℝ)^m*B₁*(3:ℝ)^(b+1)*L) := by
  obtain ⟨K,hK,hComm⟩ := exists_tame_piola_multiplierCommutator_norm
  refine ⟨K,hK,?_⟩
  intro T κ hT hκ b m n hb hbm hm G D hG hD u d₀ d₁ hu B₀ B₁ L H hB₀ hB₁ hL hH
    hLow hHigh hCoeffs hEq
  let S₀ := K*(2:ℝ)^m*B₀
  let S₁ := K*(2:ℝ)^m*B₁
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hS₁ : 0 ≤ S₁ := by dsimp only [S₁]; positivity
  have hTame (i : Fin m → Fin 3) (C : List Space → SpaceTime → Space →L[ℝ] Space)
      (hC : ∀ l : List Space, l.length ≤ n → MemLp (C l) ∞ (labelSlabMeasure T))
      (hMem : C ∈ ({G,D} : Set (List Space → SpaceTime → Space →L[ℝ] Space))) :
      ‖spatialWeakCommutator (piolaSlabMultiplierTo n hC) u ((List.ofFn i).map axis)‖ ≤
        S₀*‖spatialWordTimeControl u (m-1)‖+S₁*‖spatialWordTimeControl u b‖ := by
    obtain ⟨C₀,hC₀⟩ := hCoeffs C hMem
    let I := List.ofFn i
    have hi : I.length = m := List.length_ofFn
    have h := hComm n I b (hi.symm ▸ hm) hb (hi.symm ▸ hbm) C C₀ hC u hu hB₀ hB₁
      (by simpa only [hi] using hC₀)
    simp only [hi,I] at h
    exact h.trans_eq (by dsimp only [S₀,S₁]; ring)
  exact piola_wordMaximum_le_of_tame_commutators hT hκ (by omega : 0 < m) hG hD
    u d₀ d₁ S₀ S₁ hS₀ hS₁ hH hL hHigh hLow hEq
    (fun i => ⟨hTame i G hG (by simp),hTame i D hD (by simp)⟩)

end ChaplyginBlowup.Acoustic
