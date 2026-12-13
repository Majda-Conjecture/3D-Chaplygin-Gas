import ChaplyginBlowup.AcousticBesselAdvectionTimeJets
import ChaplyginBlowup.ShiftedSpatialProductTime
import ChaplyginBlowup.SpatialL2ListSum

/-! The shifted scalar products in the Jacobi formula use the actual
ordered weak derivatives from the Bessel source construction. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

/-- The two conventions list the same differentiations in reverse
order. This identity needs no interchange of mixed derivatives. -/
theorem spatialCoefficientJet_eq_reverse_ordered (S : List (Fin 3)) (v : Space → ℂ) :
    spatialCoefficientJet S v = orderedDerivative (S.reverse.map axis) v := by
  induction S generalizing v with
  | nil => rfl
  | cons i S ih =>
    simp only [spatialCoefficientJet,ih,List.reverse_cons,List.map_append,List.map_cons,
      List.map_nil,orderedDerivative_append_eq,orderedDerivative] <;> rfl

set_option maxHeartbeats 18000000 in
theorem exists_complexShiftedCoefficient_timeJets_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (v : ℝ → Space → ℂ) (hv : ∀ t, ContDiff ℝ ∞ (v t))
      (S : List (Fin 3)) (b n mA : ℕ),
      5 ≤ b → b ≤ n → n ≤ mA →
      ∀ (B : List Space → ℝ),
      (∀ t l x, ‖orderedDerivative l (spatialCoefficientJet S (v t)) x‖ ≤ B l) →
      (∀ l, AEStronglyMeasurable
        (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet S (v z.1)) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) →
      ∀ hMem : ∀ t, MemLp (spatialCoefficientJet S (v t)) ⊤ (volume : Measure Space),
      ∀ (A : ℝ → List Space → SpatialL2) (U : List Space → TimeL2 T SpatialL2),
      HasTimeL2SpatialWeakDerivativesTo n U →
      ∀ {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ mA → (A t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t)) ∧
        HasSpatialWeakDerivativesTo mA (A t) ∧
        (∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) ∧
        (∀ k ≤ mA, spatialWordMaximum (A t) k ≤ A₁)) →
      ∃ V : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂timeMeasure T, V [] t = scalarCoefficientL2 (hMem t) (U [] t)) ∧
        HasTimeL2SpatialWeakDerivativesTo n V ∧
        ∀ I : List (Fin 3), I.length ≤ n → I.length+S.length ≤ n+2 →
          I.length+S.length ≤ mA →
          ‖V (I.map axis)‖ ≤ (2:ℝ)^I.length*C*
            (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U n‖) := by
  obtain ⟨D,hD,hTame⟩ := exists_shiftedSpatialProduct_timeL2_bound (K := ℂ) (L := ℂ) (E := ℂ)
  let P := ContinuousLinearMap.mul ℝ ℂ
  let C := D*(‖P‖+1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro T v hv S b n mA hb hbn hnA B hB hM hMem A U hU A₀ A₁ hA₀ hA₁ hA
  let a (t : ℝ) (l : List Space) := orderedDerivative l (v t)
  let w (t : ℝ) := spatialCoefficientJet S (v t)
  have hw (t : ℝ) : ContDiff ℝ ∞ (w t) :=
    spatialCoefficientJet_contDiff (hv t) S
  obtain ⟨V,hV,hV₀,hDV⟩ := exists_complexCoefficient_timeJets n w hw B hB hM U hU
  refine ⟨V,hV₀,hDV,?_⟩
  intro I hI hIS hISA
  have hA' : ∀ᵐ t ∂timeMeasure T,
      (∀ l, ContDiff ℝ ∞ (a t l)) ∧
      (∀ l (i : Fin 3) x, fderiv ℝ (a t l) x (axis i) = a t (axis i::l) x) ∧
      (∀ l : List Space, l.length ≤ mA → (A t l : Space → ℂ) =ᵐ[volume] a t l) ∧
      HasSpatialWeakDerivativesTo mA (A t) ∧
      (∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) ∧
      (∀ k ≤ mA, spatialWordMaximum (A t) k ≤ A₁) := by
    filter_upwards [hA] with t ht
    exact ⟨fun l => contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hv t).contDiffOn),
      fun _ _ _ => rfl,ht⟩
  have hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      V (I.map axis) t x = ((derivativePartitions I).map (fun p y =>
        P (a t ((p.1++S.reverse).map axis) y) (U (p.2.map axis) t y))).sum x := by
    filter_upwards [hV (I.map axis)] with t ht
    rw [ht,derivativePartitions_map,List.map_map]
    apply spatialL2_coe_listSum
    intro p _
    have he : orderedDerivative (p.1.map axis) (w t) = a t ((p.1++S.reverse).map axis) := by
      rw [show w t = orderedDerivative (S.reverse.map axis) (v t) from
        spatialCoefficientJet_eq_reverse_ordered S (v t)]
      simp only [a,List.map_append,orderedDerivative_append_eq]
    have hSmooth : ContDiff ℝ ∞ (orderedDerivative (p.1.map axis) (w t)) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (p.1.map axis) (hw t).contDiffOn)
    have hBounded : MemLp (orderedDerivative (p.1.map axis) (w t)) ⊤ (volume : Measure Space) :=
      memLp_top_of_bound hSmooth.continuous.aestronglyMeasurable (B (p.1.map axis))
        (Eventually.of_forall (hB t (p.1.map axis)))
    change ∀ᵐ x ∂(volume : Measure Space),
      (scalarCoefficientL2 hBounded (U (p.2.map axis) t)) x =
        P (a t ((p.1++S.reverse).map axis) x) (U (p.2.map axis) t x)
    filter_upwards [scalarCoefficientL2_ae hBounded (U (p.2.map axis) t)] with x hx
    rw [hx,he]
    rfl
  refine (hTame a A U P I S.reverse b n mA hb hbn hnA hI
    (by simpa only [List.length_reverse] using hIS) (by simpa only [List.length_reverse] using hISA)
    hU hA₀ hA₁ hA' (V (I.map axis)) hRep).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hD.le) (by positivity))
    (by positivity)

set_option maxHeartbeats 12000000 in
theorem exists_besselAdvectionProduct_timeJets_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
      (hvSmooth : ∀ t j, ContDiff ℝ ∞ (v t j))
      (S : List (Fin 3)) (hS : S.length ≤ 3) (b n mA : ℕ),
      5 ≤ b → b ≤ n → n ≤ mA →
      ∀ (B : Fin 3 → List Space → ℝ),
      (∀ j t l x, ‖orderedDerivative l (spatialCoefficientJet S (v t j)) x‖ ≤ B j l) →
      (∀ j l, AEStronglyMeasurable
        (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet S (v z.1 j)) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) →
      ∀ (A : Fin 3 → ℝ → List Space → SpatialL2) (U : Fin 3 → List Space → TimeL2 T SpatialL2),
      (∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j)) →
      ∀ {A₀ A₁ M₀ M₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ j, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ mA →
          (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
        HasSpatialWeakDerivativesTo mA (A j t) ∧
        (∀ k ≤ b, spatialWordMaximum (A j t) k ≤ A₀) ∧
        (∀ k ≤ mA, spatialWordMaximum (A j t) k ≤ A₁)) →
      (∀ j, ‖timeSpatialWordControl (U j) b‖ ≤ M₀) →
      (∀ j, ‖timeSpatialWordControl (U j) n‖ ≤ M₁) →
      ∃ V : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂timeMeasure T,
          V [] t = besselAdvectionProductL2 (v t) (hv t) S hS (fun j => U j [] t)) ∧
        HasTimeL2SpatialWeakDerivativesTo n V ∧
        ∀ I : List (Fin 3), I.length ≤ n → I.length+S.length ≤ n+2 →
          I.length+S.length ≤ mA →
          ‖V (I.map axis)‖ ≤ (2:ℝ)^I.length*C*(A₁*M₀+A₀*M₁) := by
  obtain ⟨C,hC,hMul⟩ := exists_complexShiftedCoefficient_timeJets_bound
  refine ⟨3*C,by positivity,?_⟩
  intro T v hv hvSmooth S hS b n mA hb hbn hnA B hB hM A U hU A₀ A₁ M₀ M₁ hA₀ hA₁ hA hM₀ hM₁
  choose W hW₀ hW hNorm using fun j : Fin 3 =>
    hMul (fun t => v t j) (fun t => hvSmooth t j) S b n mA hb hbn hnA
      (B j) (hB j) (hM j) (fun t => (hv t j S hS).2) (A j) (U j) (hU j) hA₀ hA₁ (hA j)
  let V (l : List Space) := ∑ j,W j l
  refine ⟨V,?_,HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ W (fun j _ => hW j),?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => W j []),ae_all_iff.mpr hW₀] with t ht h
    rw [show V [] t = ∑ j,W j [] t from ht,besselAdvectionProductL2]
    exact Finset.sum_congr rfl fun j _ => h j
  · intro I hI hIS hISA
    let l := I.map axis
    calc
      ‖V l‖ ≤ ∑ j,‖W j l‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3,(2:ℝ)^I.length*C*(A₁*M₀+A₀*M₁) := by
        apply Finset.sum_le_sum
        intro j _
        refine (hNorm j I hI hIS hISA).trans ?_
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hM₀ j) hA₁)
          (mul_le_mul_of_nonneg_left (hM₁ j) hA₀.le)) (by positivity)
      _ = (2:ℝ)^I.length*(3*C)*(A₁*M₀+A₀*M₁) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring

end ChaplyginBlowup.Sobolev
