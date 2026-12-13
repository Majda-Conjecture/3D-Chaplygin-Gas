import ChaplyginBlowup.LocalSobolevTwo
import ChaplyginBlowup.WeakSobolevWordInterpolation

/-! A scalar local Sobolev estimate gives the same two-derivative bound
for Hilbert-valued fields. The derivative-word estimate then applies to
mixed products with only one high-order factor. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup

open Acoustic Newtonian VectorPotential

variable {K L E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 6000000 in
theorem exists_smoothHilbert_wordSupBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : List Space → Space → K) (u : List Space → HilbertSpatialL2 K)
        (m : ℕ),
      (∀ l, ContDiff ℝ ∞ (f l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (f l) x (axis i) = f (axis i::l) x) →
      (∀ l : List Space, l.length ≤ m → (u l : Space → K) =ᵐ[volume] f l) →
      ∀ l : List Space, l.length+2 ≤ m → ∀ x, ‖f l x‖ ≤
        C*∑ i : Fin 3, (‖u l‖+2*‖u (axis i::l)‖+‖u (axis i::axis i::l)‖) := by
  obtain ⟨C,hC,hSob⟩ := Sobolev.exists_scalar_sup_bound_of_two_derivatives
  refine ⟨C,hC,?_⟩
  intro f u m hSmooth hDer hRep l hLength x
  let P := innerSL ℝ (f l x)
  let g (j : List Space) := P ∘ f j
  let Q := P.compLpL 2 (volume : Measure Space)
  have hP : ‖P‖ ≤ ‖f l x‖ := opNorm_le_bound _ (norm_nonneg _) fun y => by
    simpa only [P,innerSL_apply_apply,Real.norm_eq_abs] using abs_real_inner_le_norm (f l x) y
  have hQ : ‖Q‖ ≤ ‖f l x‖ :=
    (P.norm_compLpL_le (p := 2) (μ := (volume : Measure Space))).trans hP
  have hg (j : List Space) : ContDiff ℝ ∞ (g j) := P.contDiff.comp (hSmooth j)
  have hgd (j : List Space) (i : Fin 3) : partialDerivative (g j) i = g (axis i::j) := by
    funext y
    have hC := (P.hasFDerivAt.comp y ((hSmooth j).differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (g j) y (axis i) = P (f (axis i::j) y)
    rw [show fderiv ℝ (g j) y = _ from hC,comp_apply,hDer]
  have hLp (j : List Space) (hj : j.length ≤ m) :
      MemLp (g j) 2 (volume : Measure Space) ∧ lpNorm (g j) 2 volume ≤ ‖f l x‖*‖u j‖ := by
    have hEq : (Q (u j) : Space → ℝ) =ᵐ[volume] g j := by
      refine (P.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (u j)).trans ?_
      exact (hRep j hj).mono fun y hy => congrArg P hy
    have hMem := (Lp.memLp (Q (u j))).ae_eq hEq
    refine ⟨hMem,?_⟩
    rw [← toReal_eLpNorm hMem.1, eLpNorm_congr_ae hEq.symm,← Lp.norm_def]
    exact Q.le_of_opNorm_le hQ _
  have hd₁ (i : Fin 3) : MemLp (partialDerivative (g l) i) 2 volume := by
    rw [hgd]
    exact (hLp _ (by simp only [List.length_cons]; omega)).1
  have hd₂ (i : Fin 3) : MemLp (partialDerivative (partialDerivative (g l) i) i) 2 volume := by
    rw [hgd,hgd]
    exact (hLp _ (by simp only [List.length_cons]; omega)).1
  have hBound := hSob (g l) (hg l) (hLp l (by omega)).1 hd₁ hd₂ x
  simp_rw [hgd] at hBound
  by_cases hZero : f l x = 0
  · rw [hZero,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hZero)
  calc
    _ = ‖g l x‖ := by
      change ‖f l x‖*‖f l x‖ = ‖⟪f l x,f l x⟫_ℝ‖
      rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),pow_two]
    _ ≤ _ := hBound
    _ ≤ C*∑ i : Fin 3, (‖f l x‖*‖u l‖+2*(‖f l x‖*‖u (axis i::l)‖)+
        ‖f l x‖*‖u (axis i::axis i::l)‖) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact sum_le_sum fun i _ => add_le_add
        (add_le_add (hLp l (by omega)).2
          (mul_le_mul_of_nonneg_left (hLp (axis i::l) (by simp only [List.length_cons]; omega)).2 (by norm_num)))
        (hLp (axis i::axis i::l) (by simp only [List.length_cons]; omega)).2
    _ = C*∑ i : Fin 3, ‖f l x‖*(‖u l‖+2*‖u (axis i::l)‖+‖u (axis i::axis i::l)‖) := by
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem spatialWord_cons {n : ℕ} (i : Fin 3) (w : Fin n → Fin 3) :
    (List.ofFn (Fin.cons i w)).map axis = axis i::(List.ofFn w).map axis := by
  rw [List.ofFn_succ,List.map_cons,Fin.cons_zero]
  simp only [Fin.cons_succ]

variable [CompleteSpace K] [CompleteSpace L]

set_option maxHeartbeats 10000000 in
/-- Put one genuine derivative word in L∞ and the other in L².
Only one factor pays the high derivative norm. -/
theorem exists_tame_spatialWord_productBound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : List Space → Space → K) (u : List Space → HilbertSpatialL2 K)
        (v : List Space → HilbertSpatialL2 L),
      (∀ l, ContDiff ℝ ∞ (f l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (f l) x (axis i) = f (axis i::l) x) →
      ∀ {b m k l : ℕ}, k+2 ≤ m → l ≤ m → k+2+l ≤ m+b →
      (∀ w : List Space, w.length ≤ m → (u w : Space → K) =ᵐ[volume] f w) →
      (∀ w : List Space, w.length < m → ∀ d, IsSpatialWeakDerivative d (u w) (u (d::w))) →
      (∀ w : List Space, w.length < m → ∀ d, IsSpatialWeakDerivative d (v w) (v (d::w))) →
      ∀ {U₀ V₀ U₁ V₁ : ℝ}, 0 < U₀ → 0 < V₀ →
      (∀ r ≤ b, spatialWordMaximum u r ≤ U₀) →
      (∀ r ≤ b, spatialWordMaximum v r ≤ V₀) →
      (∀ r ≤ m, spatialWordMaximum u r ≤ U₁) →
      (∀ r ≤ m, spatialWordMaximum v r ≤ V₁) →
      ∀ (w : Fin k → Fin 3) (w' : Fin l → Fin 3) (P : K →L[ℝ] L →L[ℝ] E),
      let q := (List.ofFn w).map axis
      let q' := (List.ofFn w').map axis
      let H (x : Space) := P (f q x) (v q' x)
      MemLp H 2 (volume : Measure Space) ∧
        lpNorm H 2 (volume : Measure Space) ≤ C*‖P‖*max (U₁*V₀) (U₀*V₁) := by
  obtain ⟨C,hC,hSup⟩ := exists_smoothHilbert_wordSupBound (K := K)
  refine ⟨12*C,by positivity,?_⟩
  intro f u v hF hDer b m k l hK hl hSum hRep hu hv U₀ V₀ U₁ V₁ hU₀ hV₀
    hU hV hUh hVh w w' P q q' H
  let B := ∑ i : Fin 3, (‖u q‖+2*‖u (axis i::q)‖+‖u (axis i::axis i::q)‖)
  have hq : q.length+2 ≤ m := by simpa [q] using hK
  let M := max (U₁*V₀) (U₀*V₁)
  have hB : 0 ≤ B := sum_nonneg fun i _ => by positivity
  have hWord {r : ℕ} (ξ : Fin r → Fin 3) (hr : r ≤ k+2) :
      ‖u ((List.ofFn ξ).map axis)‖*‖v q'‖ ≤ M :=
    (mul_le_mul (norm_weakWord_le_maximum u ξ) (norm_weakWord_le_maximum v w')
      (norm_nonneg _) (spatialWordMaximum_nonneg u r)).trans
        (spatialWordMaximum_tame_product u v (by omega) hl (by omega) hu hv hU₀ hV₀ hU hV hUh hVh)
  have hBudget : B*‖v q'‖ ≤ 12*M := by
    unfold B
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _i : Fin 3, 4*M := by
        apply sum_le_sum
        intro i _
        have h₀ : ‖u q‖*‖v q'‖ ≤ M := hWord w (by omega)
        have h₁ : ‖u (axis i::q)‖*‖v q'‖ ≤ M := by
          simpa only [spatialWord_cons,q] using hWord (Fin.cons i w) (by omega)
        have h₂ : ‖u (axis i::axis i::q)‖*‖v q'‖ ≤ M := by
          simpa only [spatialWord_cons,q] using hWord (Fin.cons i (Fin.cons i w)) (by omega)
        simp only [add_mul,mul_assoc]
        linarith only [h₀,h₁,h₂]
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  let D := ‖P‖*(C*B)
  have hD : 0 ≤ D := mul_nonneg P.opNorm_nonneg (mul_nonneg hC.le hB)
  have hBd (x : Space) : ‖H x‖ ≤ D*‖v q' x‖ := calc
    _ ≤ ‖P (f q x)‖*‖v q' x‖ := (P (f q x)).le_opNorm _
    _ ≤ (‖P‖*‖f q x‖)*‖v q' x‖ :=
      mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hSup f u m hF hDer hRep q hq x) P.opNorm_nonneg) (norm_nonneg _)
  have hMeas : AEStronglyMeasurable H (volume : Measure Space) :=
    (show Continuous (fun e : (L →L[ℝ] E) × L => e.1 e.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((P.continuous.comp (hF q).continuous).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable _))
  have hMem := (Lp.memLp (v q')).of_le_mul hMeas (Eventually.of_forall hBd)
  refine ⟨hMem,?_⟩
  have hNorm := lpNorm_mono_real ((Lp.memLp (v q')).norm.const_mul D) hBd
  change lpNorm H 2 volume ≤ lpNorm (D • fun x => ‖v q' x‖) 2 volume at hNorm
  have hVNorm : lpNorm (v q' : Space → L) 2 volume = ‖v q'‖ := by
    rw [← toReal_eLpNorm (Lp.aestronglyMeasurable (v q')),← Lp.norm_def]
  rw [lpNorm_const_smul] at hNorm
  change lpNorm H 2 volume ≤ ‖D‖ * lpNorm (fun x => ‖v q' x‖) 2 volume at hNorm
  rw [Real.norm_of_nonneg hD,lpNorm_norm (Lp.aestronglyMeasurable (v q')),hVNorm] at hNorm
  calc
    _ ≤ D*‖v q'‖ := hNorm
    _ = (‖P‖*C)*(B*‖v q'‖) := by dsimp only [D]; ring
    _ ≤ (‖P‖*C)*(12*M) := mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ = _ := by ring

end ChaplyginBlowup
