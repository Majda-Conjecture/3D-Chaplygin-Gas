import ChaplyginBlowup.AcousticFixedCoefficientTimeBound
import ChaplyginBlowup.WeakSobolevTameProduct

/-! A finite spatial Leibniz estimate for a jointly measurable complex
coefficient. Time continuity in the spatial supremum norm is unnecessary. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 21000000 in
theorem exists_finiteMeasurableComplexCoefficient_timeJets_norm_ae {T : ℝ} (n : ℕ)
    (a : ℝ → Space → ℂ) (ha : ∀ t, ContDiff ℝ ∞ (a t))
    (cap : List Space → ℝ) (hCap₀ : ∀ l, 0 ≤ cap l)
    (hCap : ∀ l, l.length ≤ n → ∀ t x, ‖orderedDerivative l (a t) x‖ ≤ cap l)
    (hMeas : ∀ l, l.length ≤ n →
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a z.1) z.2)
        ((timeMeasure T).prod (volume : Measure Space)))
    (hMem : ∀ t, MemLp (a t) ⊤ (volume : Measure Space))
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCoef : ∀ w : List (Fin 3), w.length ≤ n → ∀ᵐ t ∂timeMeasure T, ∀ x,
      ‖orderedDerivative (w.map axis) (a t) x‖ ≤ C)
    (hNorm : ∀ w : List (Fin 3), w.length ≤ n → ‖U (w.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = scalarCoefficientL2 (hMem t) (U [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ w : List (Fin 3), w.length ≤ n →
        ‖V (w.map axis)‖ ≤ ((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(C*M) := by
  classical
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  let J (l : List Space) (z : SpaceTime) :=
    if l.length ≤ n then orderedDerivative l (a z.1) z.2 else 0
  have hSmooth (l : List Space) (t : ℝ) : ContDiff ℝ ∞ (fun x => J l (t,x)) := by
    by_cases h : l.length ≤ n
    · simpa only [J,if_pos h] using
        contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (ha t).contDiffOn)
    · simp only [J,if_neg h]
      exact contDiff_const
  have hJ (l : List Space) (z : SpaceTime) : ‖J l z‖ ≤ cap l := by
    by_cases h : l.length ≤ n
    · simpa only [J,if_pos h] using hCap l h z.1 z.2
    · simpa only [J,if_neg h,norm_zero] using hCap₀ l
  have hJmeas (l : List Space) : AEStronglyMeasurable (J l) μ := by
    by_cases h : l.length ≤ n
    · simpa only [J,if_pos h] using hMeas l h
    · simpa only [J,if_neg h] using (aestronglyMeasurable_const (b := (0:ℂ)) (μ := μ))
  have hSlice (l : List Space) (t : ℝ) : MemLp (fun x => J l (t,x)) ⊤ (volume : Measure Space) :=
    memLp_top_of_bound (hSmooth l t).continuous.aestronglyMeasurable (cap l)
      (Eventually.of_forall fun x => hJ l (t,x))
  let P := ContinuousLinearMap.mul ℝ ℂ
  let A (t : ℝ) (l : List Space) := spatialCoefficientL2 (P.comp_memLp' (hSlice l t))
  have hA (t : ℝ) (l : List Space) (u : SpatialL2) : A t l u = scalarCoefficientL2 (hSlice l t) u := by
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae (P.comp_memLp' (hSlice l t)) u,
      scalarCoefficientL2_ae (hSlice l t) u] with x hx h'
    change A t l u x = P (J l (t,x)) (u x) at hx
    rw [hx,h'] <;> rfl
  choose L _ hL using fun l =>
    exists_complexSlabMultiplier (hCap₀ l) (J l) (hJmeas l)
      (Eventually.of_forall (hJ l)) (hSlice l)
  have hL' (l : List Space) (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂τ, L l u t = A t l (u t) := (hL l u).mono fun t ht =>
    ht.trans (hA t l (u t)).symm
  have hProd (t : ℝ) (l : List Space) (e : Space) (hl : l.length < n)
      {u v : SpatialL2} (h : IsSpatialWeakDerivative e u v) :
      IsSpatialWeakDerivative e (A t l u) (A t (e::l) u+A t l v) := by
    let f (l : List Space) (x : Space) := P (J l (t,x))
    have hf (l : List Space) : ContDiff ℝ ∞ (f l) := P.contDiff.comp (hSmooth l t)
    have hD (e : Space) : f (e::l) = fun x => fderiv ℝ (f l) x e := by
      have he : (e::l).length ≤ n := by simp only [List.length_cons]; omega
      funext x
      have hF := (P.hasFDerivAt.comp x (((hSmooth l t).differentiable (by simp) x).hasFDerivAt)).fderiv
      change P (J (e::l) (t,x)) = fderiv ℝ (P ∘ fun y => J l (t,y)) x e
      rw [hF]
      simp only [J,if_pos he,if_pos hl.le,comp_apply,orderedDerivative,directional]
    let D := ∑ i : Fin 3, cap (axis i::l)
    have hD₀ : 0 ≤ D := Finset.sum_nonneg fun i _ => hCap₀ _
    have hBound (x : Space) : ‖fderiv ℝ (f l) x‖ ≤ D := by
      refine (opNorm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← congrFun (hD (axis i)) x]
      exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans (hJ _ (t,x))
    rw [add_comm]
    exact h.coefficient_of_successor (P.comp_memLp' (hSlice l t)) (P.comp_memLp' (hSlice (e::l) t))
      ((hf l).of_le (by simp)) hD₀ hBound (hD e)
  let W (p : List Space × List Space) := L p.1 (U p.2)
  let V (l : List Space) := ((derivativePartitions l).map W).sum
  have hSum (S : List (List Space × List Space)) : ∀ᵐ t ∂τ,
      (S.map W).sum t = (S.map fun p => A t p.1 (U p.2 t)).sum := by
    induction S with
    | nil =>
      simp only [List.map_nil,List.sum_nil]
      exact (Lp.coeFn_zero SpatialL2 2 τ).mono fun t h => by simpa only [Pi.zero_apply] using h
    | cons p S ih =>
      simp only [List.map_cons,List.sum_cons]
      filter_upwards [Lp.coeFn_add (W p) (S.map W).sum,hL' p.1 (U p.2),ih] with t h₁ h₂ h₃
      rw [show (W p+(S.map W).sum) t = W p t+(S.map W).sum t from h₁,h₂,h₃]
  have hV (l : List Space) : ∀ᵐ t ∂τ,
      V l t = orderedJetProduct (A t) (fun j => U j t) l := hSum (derivativePartitions l)
  refine ⟨V,?_,?_,?_⟩
  · filter_upwards [hV []] with t ht
    rw [orderedJetProduct_nil,hA] at ht
    rw [ht]
    apply Lp.ext
    filter_upwards [scalarCoefficientL2_ae (hSlice [] t) (U [] t),
      scalarCoefficientL2_ae (hMem t) (U [] t)] with x hx h
    rw [hx,h]
    simp only [J,List.length_nil,Nat.zero_le,if_true,orderedDerivative]
  · intro l e hl
    let I := (derivativePartitions l).toFinset
    have hU' : ∀ᵐ t ∂τ, ∀ p ∈ I, IsSpatialWeakDerivative e (U p.2 t) (U (e::p.2) t) := by
      apply I.eventually_all.mpr
      intro p hp
      have hLen := derivativePartitions_length (List.mem_toFinset.mp hp)
      exact hU p.2 e (by omega)
    filter_upwards [hV l,hV (e::l),hU'] with t h₁ h₂ h₃
    rw [h₁,h₂]
    apply orderedJetProduct_weakDerivative (A t) (fun j => U j t) l e e
    intro p hp
    have hLen := derivativePartitions_length hp
    exact hProd t p.1 e (by omega) (h₃ p (List.mem_toFinset.mpr hp))
  · intro w hw
    have hBound (j : List (Fin 3)) : ∀ᵐ t ∂τ, j.length ≤ w.length →
        ‖A t (j.map axis)‖ ≤ C := by
      by_cases hj : j.length ≤ w.length
      · have hLen : (j.map axis).length ≤ n := by simpa only [List.length_map] using hj.trans hw
        filter_upwards [hCoef j (hj.trans hw)] with t ht _
        apply spatialCoefficientL2_norm_le _ hC
        exact Eventually.of_forall fun x => (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans
          (by simpa only [J,if_pos hLen] using ht x)
      · exact Eventually.of_forall fun _ h => False.elim (hj h)
    exact norm_timeL2_orderedJetProduct_le_of_operatorBound A U (V (w.map axis)) w hC hM
      (ae_all_iff.mpr hBound) (fun j hj => hNorm j (hj.trans hw)) (hV _)

set_option maxHeartbeats 21000000 in
theorem exists_finiteMeasurableComplexCoefficient_timeJets_norm {T : ℝ} (n : ℕ)
    (a : ℝ → Space → ℂ) (ha : ∀ t, ContDiff ℝ ∞ (a t))
    (cap : List Space → ℝ) (hCap₀ : ∀ l, 0 ≤ cap l)
    (hCap : ∀ l, l.length ≤ n → ∀ t x, ‖orderedDerivative l (a t) x‖ ≤ cap l)
    (hMeas : ∀ l, l.length ≤ n →
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a z.1) z.2)
        ((timeMeasure T).prod (volume : Measure Space)))
    (hMem : ∀ t, MemLp (a t) ⊤ (volume : Measure Space))
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCoef : ∀ w : List (Fin 3), w.length ≤ n → cap (w.map axis) ≤ C)
    (hNorm : ∀ w : List (Fin 3), w.length ≤ n → ‖U (w.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = scalarCoefficientL2 (hMem t) (U [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ w : List (Fin 3), w.length ≤ n →
        ‖V (w.map axis)‖ ≤ ((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(C*M) := by
  exact exists_finiteMeasurableComplexCoefficient_timeJets_norm_ae n a ha cap hCap₀ hCap hMeas hMem U hU hC hM
    (fun w hw => Eventually.of_forall fun t x =>
      (hCap (w.map axis) (by simpa only [List.length_map] using hw) t x).trans (hCoef w hw)) hNorm

set_option maxHeartbeats 9000000 in
theorem exists_coordinateCoefficient_wordBound_of_sobolevSlices :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T H : ℝ}, ∀ (m : ℕ) (a : ℝ → Space → ℂ), (∀ t, ContDiff ℝ ∞ (a t)) →
    ∀ (U : ℝ → List Space → SpatialL2),
    (∀ᵐ t ∂timeMeasure T,
      (∀ l, l.length ≤ m+2 → (U t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (a t)) ∧
      ∀ k ≤ m+2, spatialWordMaximum (U t) k ≤ H) →
    ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T, ∀ x,
      ‖orderedDerivative (w.map axis) (a t) x‖ ≤ K*H := by
  obtain ⟨C,hC,hSup⟩ := exists_smoothHilbert_wordSupBound (K := ℂ)
  refine ⟨12*C,by positivity,?_⟩
  intro T H m a ha U hU w hw
  filter_upwards [hU] with t ht x
  have hNorm (j : List (Fin 3)) (hj : j.length ≤ m+2) : ‖U t (j.map axis)‖ ≤ H := by
    have h := (norm_weakWord_le_maximum (U t) j.get).trans (ht.2 _ hj)
    simpa only [List.ofFn_get] using h
  have h := hSup (fun l => orderedDerivative l (a t)) (U t) (m+2)
    (fun l => contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (ha t).contDiffOn))
    (fun _ _ _ => rfl) ht.1 (w.map axis) (by simp only [List.length_map]; omega) x
  calc
    _ ≤ C*∑ _i : Fin 3, (H+2*H+H) := h.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => add_le_add (add_le_add (hNorm w (by omega))
        (mul_le_mul_of_nonneg_left (hNorm (i::w) (by simp only [List.length_cons]; omega)) (by norm_num)))
        (hNorm (i::i::w) (by simp only [List.length_cons]; omega))) hC.le)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end ChaplyginBlowup.Sobolev
