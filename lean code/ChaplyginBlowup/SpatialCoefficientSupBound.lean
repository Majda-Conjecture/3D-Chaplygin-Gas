import ChaplyginBlowup.SpatialJetSupremum
import ChaplyginBlowup.HilbertOperatorEntries
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! Control the spatial multiplier and its time continuity using
    just two extra spatial derivatives of the actual coefficient. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Sobolev VectorPotential

set_option maxHeartbeats 8200000 in
theorem exists_twoDerivative_spatialCoefficient_sup_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Space → E}, ContDiff ℝ ∞ f →
    MemLp f 2 (volume : Measure Space) →
    (∀ i : Fin 3, MemLp (coordinateJet f [i]) 2 (volume : Measure Space)) →
    (∀ i : Fin 3, MemLp (coordinateJet f [i,i]) 2 (volume : Measure Space)) →
    ∀ x, ‖f x‖ ≤ C*∑ i : Fin 3, (lpNorm f 2 volume+
      2*lpNorm (coordinateJet f [i]) 2 volume+lpNorm (coordinateJet f [i,i]) 2 volume) := by
  obtain ⟨C,hC,hSob⟩ := exists_scalar_sup_bound_of_two_derivatives
  refine ⟨C,hC,?_⟩
  intro f hf h₀ h₁ h₂ x
  by_cases hZero : f x = 0
  · rw [hZero,norm_zero]
    exact mul_nonneg hC.le (sum_nonneg fun _ _ => by
      exact add_nonneg (add_nonneg lpNorm_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg))
        lpNorm_nonneg)
  have hPos : 0 < ‖f x‖ := norm_pos_iff.mpr hZero
  let L := (‖f x‖⁻¹:ℝ) • innerSL ℝ (f x)
  have hL (y : E) : ‖L y‖ ≤ ‖y‖ := by
    rw [show L y = ‖f x‖⁻¹*⟪f x,y⟫ by simp only [L,smul_apply,innerSL_apply_apply,smul_eq_mul],
      norm_mul,Real.norm_eq_abs (‖f x‖⁻¹),abs_of_pos (inv_pos.mpr hPos),Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (f x) y) (inv_nonneg.mpr hPos.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ hPos.ne',one_mul])
  have hLx : L (f x) = ‖f x‖ := by
    simp only [L,smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,smul_eq_mul,pow_two,
      ← mul_assoc,inv_mul_cancel₀ hPos.ne',one_mul]
  have hComp (g : Space → E) (hg : MemLp g 2 (volume : Measure Space)) :
      MemLp (L ∘ g) 2 (volume : Measure Space) ∧ lpNorm (L ∘ g) 2 volume ≤ lpNorm g 2 volume := by
    refine ⟨hg.mono (L.continuous.comp_aestronglyMeasurable hg.1) (Eventually.of_forall fun z => hL (g z)),?_⟩
    rw [← lpNorm_norm hg.1]
    exact lpNorm_mono_real hg.norm fun z => hL (g z)
  have hD (i : Fin 3) (J : List (Fin 3)) :
      partialDerivative (L ∘ coordinateJet f J) i = L ∘ coordinateJet f (i::J) := by
    funext y
    change directional (axis i) (L ∘ coordinateJet f J) y = L (directional (axis i) (coordinateJet f J) y)
    have h := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (J.map axis) hf.contDiffOn)
    exact directional_map L _ (h.differentiable (by simp) y)
  let g := L ∘ f
  have hg : ContDiff ℝ ∞ g := L.contDiff.comp hf
  have hD₁ (i : Fin 3) : partialDerivative g i = L ∘ coordinateJet f [i] := hD i []
  have hD₂ (i : Fin 3) : partialDerivative (partialDerivative g i) i = L ∘ coordinateJet f [i,i] := by
    rw [hD₁,hD]
  have h := hSob g hg (hComp f h₀).1 (fun i => by rw [hD₁]; exact (hComp _ (h₁ i)).1)
    (fun i => by rw [hD₂]; exact (hComp _ (h₂ i)).1) x
  have hx : ‖g x‖ = ‖f x‖ := by
    change ‖L (f x)‖ = _
    rw [hLx,Real.norm_of_nonneg (norm_nonneg _)]
  rw [hx] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hC.le)
  rw [hD₂,hD₁]
  exact add_le_add (add_le_add (hComp f h₀).2
    (mul_le_mul_of_nonneg_left (hComp _ (h₁ i)).2 (by norm_num))) (hComp _ (h₂ i)).2

set_option maxHeartbeats 8600000 in
theorem exists_hilbertOperator_fixedDerivative_cap
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℕ} {N S : ℝ}, 0 ≤ N →
    ∀ (A A₀ : Space → E →L[ℝ] E), ContDiff ℝ ∞ A → ContDiff ℝ ∞ A₀ →
    let f (x : Space) := hilbertOperatorEntries B (A x-A₀ x)
    (∀ J : List (Fin 3), J.length ≤ b+2 →
      MemLp (coordinateJet f J) 2 (volume : Measure Space) ∧ lpNorm (coordinateJet f J) 2 volume ≤ N) →
    (∀ J : List (Fin 3), J.length ≤ b → ∀ x, ‖orderedDerivative (J.map axis) A₀ x‖ ≤ S) →
    ∀ J : List (Fin 3), J.length ≤ b → ∀ x, ‖orderedDerivative (J.map axis) A x‖ ≤ S+C*N := by
  obtain ⟨C,hC,hSup⟩ :=
    exists_twoDerivative_spatialCoefficient_sup_bound (E := EuclideanSpace ℝ (ι × ι))
  let A₁ := ‖hilbertMatrixAction B‖
  refine ⟨1+A₁*(12*C),by positivity,?_⟩
  intro b N S hN A A₀ hA hA₀ f hData hStatic J hJ x
  have hf : ContDiff ℝ ∞ f := (hilbertOperatorEntries B).contDiff.comp (hA.sub hA₀)
  let g := coordinateJet f J
  have hg : ContDiff ℝ ∞ g :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (J.map axis) hf.contDiffOn)
  have hNext (I : List (Fin 3)) : coordinateJet g I = coordinateJet f (I++J) := by
    simp only [g,coordinateJet,List.map_append,orderedDerivative_append_eq]
  have h₀ := hData J (by omega)
  have h₁ (i : Fin 3) := hData (i::J) (by simp only [List.length_cons]; omega)
  have h₂ (i : Fin 3) := hData (i::i::J) (by simp only [List.length_cons]; omega)
  have hUse := hSup hg h₀.1 (fun i => by rw [hNext]; exact (h₁ i).1)
    (fun i => by rw [hNext]; exact (h₂ i).1) x
  have hG : ‖g x‖ ≤ 12*C*N := calc
    _ ≤ _ := hUse
    _ ≤ C*∑ _i : Fin 3, (N+2*N+N) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply sum_le_sum
      intro i _
      simp only [hNext]
      exact add_le_add (add_le_add h₀.2 (mul_le_mul_of_nonneg_left (h₁ i).2 (by norm_num))) (h₂ i).2
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  let K := orderedDerivative (J.map axis) A x-orderedDerivative (J.map axis) A₀ x
  have hE : g x = hilbertOperatorEntries B K := by
    change orderedDerivative (J.map axis) f x = _
    rw [show orderedDerivative (J.map axis) f x = hilbertOperatorEntries B
      (orderedDerivative (J.map axis) (fun z => A z-A₀ z) x) from
        orderedDerivative_map isOpen_univ _ (hilbertOperatorEntries B) (hA.sub hA₀).contDiffOn (mem_univ x),
      orderedDerivative_sub isOpen_univ _ hA.contDiffOn hA₀.contDiffOn (mem_univ x)]
  have hAct : hilbertMatrixAction B (g x) = K := by
    rw [hE]
    exact ContinuousLinearMap.ext (hilbertMatrixAction_entries_apply B K)
  have hK : ‖K‖ ≤ A₁*(12*C)*N := by
    rw [← hAct]
    exact (((hilbertMatrixAction B).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hG (norm_nonneg _))).trans_eq (by dsimp only [A₁]; ring)
  have hA' : orderedDerivative (J.map axis) A x = orderedDerivative (J.map axis) A₀ x+K := by
    dsimp only [K]
    abel
  rw [hA']
  exact (norm_add_le _ _).trans (add_le_add (hStatic J hJ x)
    (hK.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hN)))

end ChaplyginBlowup.Acoustic
