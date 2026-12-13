import ChaplyginBlowup.LocalSobolevTwo
import ChaplyginBlowup.OrderedWordCommutatorIdentity
import ChaplyginBlowup.SoundProfileMeanInverseBaseBudget

/-! Spatial Sobolev embedding of a single smooth slice from its actual
coordinate word jets through two further spatial derivatives. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open VectorPotential DerivativeWeight

set_option maxHeartbeats 6800000 in
theorem exists_norm_orderedWordJet_le_of_sliceL2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ {A r C : ℝ}, 0 ≤ A → 1 ≤ r → 0 ≤ C →
    ∀ (m o : ℕ) (u : Space → E), ContDiff ℝ ∞ u →
    (∀ j ≤ m+2, let J (x : Space) := orderedWordJet axis u x j
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ C*weight (j+o) A r) →
    ∀ x, ‖orderedWordJet axis u x m‖ ≤ (Real.sqrt 3)^m * (Cs*C*weight (m+2+o) A r) := by
  obtain ⟨Cs,hCs,hSob⟩ := Sobolev.exists_scalar_sup_bound_of_two_derivatives
  refine ⟨12*Cs,by positivity,?_⟩
  intro A r C hA hr hC m o u hu hJ x
  let D {j : ℕ} (w : Fin j → Fin 3) := orderedDerivative ((List.ofFn w).map axis) u
  let B := C*weight (m+2+o) A r
  have hB : 0 ≤ B := by dsimp only [B,weight]; positivity
  have hD (j : ℕ) (hj : j ≤ m+2) (w : Fin j → Fin 3) :
      MemLp (D w) 2 volume ∧ lpNorm (D w) 2 volume ≤ B := by
    let P : FiniteL2Array (Fin j → Fin 3) E →L[ℝ] E := PiLp.proj 2 (fun _ : Fin j → Fin 3 => E) w
    have he : D w = P ∘ fun y => orderedWordJet axis u y j := by
      funext y
      change orderedDerivative ((List.ofFn w).map axis) u y = orderedDerivative (List.ofFn (axis ∘ w)) u y
      rw [List.map_ofFn]
    obtain ⟨hMem,hBound⟩ := hJ j hj
    have hPt (y : Space) : ‖D w y‖ ≤ ‖orderedWordJet axis u y j‖ := by
      rw [he]
      exact PiLp.norm_apply_le (orderedWordJet axis u y j) w
    have hNorm := lpNorm_mono_real hMem.norm hPt
    rw [lpNorm_norm hMem.aestronglyMeasurable] at hNorm
    exact ⟨he.symm ▸ P.comp_memLp' hMem,hNorm.trans
      (hBound.trans (mul_le_mul_of_nonneg_left (weight_mono_order hA hr (Nat.add_le_add_right hj o)) hC))⟩
  have hSmooth {j : ℕ} (w : Fin j → Fin 3) : ContDiff ℝ ∞ (D w) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hu.contDiffOn)
  let cap := 12*Cs*B
  have hCap (w : Fin m → Fin 3) : ‖D w x‖ ≤ cap := by
    let Q := innerSL ℝ (D w x)
    let g {j : ℕ} (v : Fin j → Fin 3) := Q ∘ D v
    have hPart {j : ℕ} (v : Fin j → Fin 3) (i : Fin 3) :
        partialDerivative (g v) i = g (Fin.cons i v) := by
      funext y
      change fderiv ℝ (g v) y (axis i) = Q (D (Fin.cons i v) y)
      rw [show fderiv ℝ (g v) y = Q.comp (fderiv ℝ (D v) y) from
        (Q.hasFDerivAt.comp y ((hSmooth v).differentiable (by simp) y).hasFDerivAt).fderiv]
      simp only [D,List.ofFn_succ,List.map_cons,Fin.cons_zero,Fin.cons_succ,orderedDerivative,
        directional,comp_apply]
    have hG {j : ℕ} (hj : j ≤ m+2) (v : Fin j → Fin 3) :
        MemLp (g v) 2 volume ∧ lpNorm (g v) 2 volume ≤ ‖D w x‖*B := by
      obtain ⟨hMem,hBound⟩ := hD j hj v
      have hAbs (y : Space) : ‖g v y‖ ≤ ‖D w x‖*‖D v y‖ := by
        simpa only [g,Q,Function.comp_apply,innerSL_apply_apply,Real.norm_eq_abs] using
          abs_real_inner_le_norm (D w x) (D v y)
      have hLp := lpNorm_mono_real (hMem.norm.const_smul ‖D w x‖) hAbs
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg (D w x)),
        lpNorm_norm hMem.aestronglyMeasurable] at hLp
      exact ⟨Q.comp_memLp' hMem,hLp.trans (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))⟩
    have hG₀ := hG (by omega : m ≤ m+2) w
    have hG₁ (i : Fin 3) := hG (by omega : m+1 ≤ m+2) (Fin.cons i w)
    have hG₂ (i : Fin 3) := hG (le_rfl : m+2 ≤ m+2) (Fin.cons i (Fin.cons i w))
    have hp₁ (i : Fin 3) : MemLp (partialDerivative (g w) i) 2 volume := hPart w i ▸ (hG₁ i).1
    have hp₂ (i : Fin 3) : MemLp (partialDerivative (partialDerivative (g w) i) i) 2 volume := by
      rw [hPart,hPart]
      exact (hG₂ i).1
    have hTop := hSob (g w) (Q.contDiff.comp (hSmooth w)) hG₀.1 hp₁ hp₂ x
    simp_rw [hPart] at hTop
    by_cases hz : D w x = 0
    · rw [hz,norm_zero]
      dsimp only [cap]
      positivity
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    calc
      ‖D w x‖*‖D w x‖ = ‖g w x‖ := by
        change ‖D w x‖*‖D w x‖ = ‖⟪D w x,D w x⟫_ℝ‖
        rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),pow_two]
      _ ≤ _ := hTop
      _ ≤ Cs*∑ _i : Fin 3, (‖D w x‖*B+2*(‖D w x‖*B)+‖D w x‖*B) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => add_le_add
          (add_le_add hG₀.2 (mul_le_mul_of_nonneg_left (hG₁ i).2 (by norm_num))) (hG₂ i).2) hCs.le
      _ = cap*‖D w x‖ := by simp [cap]; ring
  have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [weight]; positivity)).mp
  calc
    ‖orderedWordJet axis u x m‖^2 = ∑ w, ‖D w x‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2,orderedWordJet,D,List.map_ofFn]
    _ ≤ ∑ _w : Fin m → Fin 3, cap^2 := sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hCap w) 2
    _ = (3:ℝ)^m*cap^2 := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ = ((Real.sqrt 3)^m*(12*Cs*C*weight (m+2+o) A r))^2 := by
      have hc : ((Real.sqrt 3)^m)^2 = (3:ℝ)^m := by
        rw [← pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      calc
        _ = ((Real.sqrt 3)^m*cap)^2 := (congrArg (fun y => y*cap^2) hc.symm).trans (mul_pow _ _ _).symm
        _ = _ := by dsimp only [cap,B]; ring

end ChaplyginBlowup.Acoustic
