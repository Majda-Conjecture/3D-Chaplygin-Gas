import ChaplyginBlowup.AcousticPredecessorMultiplierCommutator
import ChaplyginBlowup.AcousticMassSourceAlgebra
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! The bounded density multiplies the same differentiated pressure
source. Its commutator pays a single highest coefficient norm and
only the lower derivatives of actual raw force minus gradient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

private def densityOperatorMap : ℝ →L[ℝ] (Space →L[ℝ] Space) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)

private theorem densityOperator_memLp_perturbation {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (l : List Space) :
    let A := orderedDerivative l (densityOperator (fun x => ρ x-1))
    let a (x : Space) := spatialOperatorEntries (A x)
    let P := spatialOperatorEntries.comp densityOperatorMap
    (l ≠ [] → A = orderedDerivative l (densityOperator ρ)) ∧
    (MemLp (orderedDerivative l (fun x => ρ x-1)) 2 (volume : Measure Space) →
      MemLp a 2 (volume : Measure Space) ∧
      lpNorm a 2 volume ≤ ‖P‖*lpNorm (orderedDerivative l (fun x => ρ x-1)) 2 volume) := by
  intro A a P
  have hShift : ContDiff ℝ ∞ (fun x => ρ x-1) := hρ.sub contDiff_const
  have hOp (x : Space) : A x = densityOperatorMap (orderedDerivative l (fun x => ρ x-1) x) :=
    orderedDerivative_map isOpen_univ l densityOperatorMap hShift.contDiffOn (mem_univ x)
  refine ⟨?_,?_⟩
  · intro hl
    funext x
    rw [hOp,orderedDerivative_sub isOpen_univ l hρ.contDiffOn contDiffOn_const (mem_univ x),
      orderedDerivative_const_nonempty (1:ℝ) l hl]
    simp only [Pi.zero_apply,sub_zero]
    exact (orderedDerivative_map isOpen_univ l densityOperatorMap hρ.contDiffOn (mem_univ x)).symm
  · intro hMem
    have he : a = P ∘ orderedDerivative l (fun x => ρ x-1) := funext fun x => by
      change spatialOperatorEntries (A x) = _
      rw [hOp]
      rfl
    rw [he]
    refine ⟨P.comp_memLp' hMem,?_⟩
    have h := lpNorm_mono_real (hMem.norm.const_mul ‖P‖) (fun x => P.le_opNorm (orderedDerivative l (fun x => ρ x-1) x))
    change lpNorm (P ∘ orderedDerivative l (fun x => ρ x-1)) 2 volume ≤
      lpNorm (‖P‖ • fun x => ‖orderedDerivative l (fun x => ρ x-1) x‖) 2 volume at h
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg _),lpNorm_norm hMem.1] at h
    exact h

set_option maxHeartbeats 16000000 in
/-- The density commutator uses only the predecessor field derivatives and
finitely many density multipliers. No current-order pressure data are assumed. -/
theorem exists_tame_densityCommutator_norm_of_predecessor :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T : ℝ} {ρ : ℝ → Space → ℝ} {b m : ℕ}, 4 ≤ b → b < m →
    ∀ (H : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (V : List Space → spaceFirstL2 T),
    HasSpatialWeakDerivativesTo (m-1) V →
    ∀ {B₀ B₁ L U : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ L → 0 ≤ U →
    (∀ j ≤ b, spatialWordMaximum V j ≤ L) →
    (∀ j ≤ m-1, spatialWordMaximum V j ≤ U) →
    (∀ᵐ t ∂timeMeasure T,
      let d (j : List Space) := orderedDerivative j (fun x => ρ t x-1)
      ContDiff ℝ ∞ (ρ t) ∧
      (∀ j : List Space, j.length ≤ m → MemLp (d j) 2 (volume : Measure Space)) ∧
      (∀ J : List (Fin 3), J.length ≤ b → lpNorm (d (J.map axis)) 2 volume ≤ B₀) ∧
      ∀ J : List (Fin 3), J.length ≤ m → lpNorm (d (J.map axis)) 2 volume ≤ B₁) →
    ∀ i : Fin m → Fin 3, let l := (List.ofFn i).map axis
      ‖spatialWeakCommutator (piolaSlabMultiplierTo m H) V l‖ ≤
        K*(2:ℝ)^m*(B₁*((3:ℝ)^(b+1)*L)+B₀*((3:ℝ)^m*U)) := by
  obtain ⟨K,hK,hTame⟩ := exists_tame_multiplierCommutator_norm_of_predecessor
  let P := spatialOperatorEntries.comp densityOperatorMap
  let N := ‖P‖+1
  have hN : 0 < N := by dsimp only [N]; positivity
  refine ⟨K*N,mul_pos hK hN,?_⟩
  intro T ρ b m hb hbm H V hV B₀ B₁ L U hB₀ hB₁ hL hU hLow hHigh hDensity i l
  let A (j : List Space) (z : SpaceTime) := orderedDerivative j (densityOperator (ρ z.1)) z.2
  let A₀ (j : List Space) (z : SpaceTime) :=
    orderedDerivative j (densityOperator (fun x => ρ z.1 x-1)) z.2
  let a (t : ℝ) (j : List Space) (x : Space) := spatialOperatorEntries (A₀ j (t,x))
  have hCoeffs : ∀ᵐ t ∂timeMeasure T,
      (∀ j ≠ [], ∀ x, A₀ j (t,x) = A j (t,x)) ∧
      (∀ j, ContDiff ℝ ∞ (a t j)) ∧
      (∀ j (e : Space) x, fderiv ℝ (a t j) x e = a t (e::j) x) ∧
      (∀ j : List Space, j.length ≤ m → MemLp (a t j) 2 (volume : Measure Space)) ∧
      (∀ J : List (Fin 3), J.length ≤ b → lpNorm (a t (J.map axis)) 2 volume ≤ N*B₀) ∧
      ∀ J : List (Fin 3), J.length ≤ m → lpNorm (a t (J.map axis)) 2 volume ≤ N*B₁ := by
    filter_upwards [hDensity] with t ht
    obtain ⟨hCt,hMem,hCt₀,hCt₁⟩ := ht
    let d (x : Space) := ρ t x-1
    have hOp : ContDiff ℝ ∞ (densityOperator d) := densityOperatorMap.contDiff.comp (hCt.sub contDiff_const)
    have hSmooth (j : List Space) : ContDiff ℝ ∞ (orderedDerivative j (densityOperator d)) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ j hOp.contDiffOn)
    have hRep (j : List Space) (hj : j.length ≤ m) := (densityOperator_memLp_perturbation hCt j).2 (hMem j hj)
    have hOpN : ‖P‖ ≤ N := le_add_of_nonneg_right zero_le_one
    refine ⟨fun j hj x => congrFun ((densityOperator_memLp_perturbation hCt j).1 hj) x,
      fun j => spatialOperatorEntries.contDiff.comp (hSmooth j),?_,fun j hj => (hRep j hj).1,?_,?_⟩
    · intro j e x
      have h := (spatialOperatorEntries.hasFDerivAt.comp x
        (((hSmooth j).differentiable (by simp) x).hasFDerivAt)).fderiv
      exact congrArg (fun M => M e) h
    · intro J hJ
      have hj : (J.map axis).length ≤ m := by simpa only [List.length_map] using hJ.trans hbm.le
      exact (hRep (J.map axis) hj).2.trans (mul_le_mul hOpN (hCt₀ J hJ) lpNorm_nonneg hN.le)
    · intro J hJ
      have hj : (J.map axis).length ≤ m := by simpa only [List.length_map] using hJ
      exact (hRep (J.map axis) hj).2.trans (mul_le_mul hOpN (hCt₁ J hJ) lpNorm_nonneg hN.le)
  have hLow' := norm_spatialWordTimeControl_le_of_wordMaximum V b hL hLow
  have hHigh' := norm_spatialWordTimeControl_le_of_wordMaximum V (m-1) hU hHigh
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hHigh'
  let w := List.ofFn i
  have hw : w.length = m := List.length_ofFn
  have h := hTame m w b (hw.symm ▸ le_refl m) hb (hw.symm ▸ hbm) A A₀ H V
    (by simpa only [hw] using hV) (mul_pos hN hB₀) (mul_nonneg hN.le hB₁)
    (by simpa only [A,hw] using hCoeffs)
  simp only [hw,w] at h
  calc
    _ ≤ K*(2:ℝ)^m*((N*B₁)*‖spatialWordTimeControl V b‖+
      (N*B₀)*‖spatialWordTimeControl V (m-1)‖) := h
    _ ≤ K*(2:ℝ)^m*((N*B₁)*((3:ℝ)^(b+1)*L)+(N*B₀)*((3:ℝ)^m*U)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hLow' (mul_nonneg hN.le hB₁))
        (mul_le_mul_of_nonneg_left hHigh' (mul_nonneg hN.le hB₀.le))) (by positivity)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
