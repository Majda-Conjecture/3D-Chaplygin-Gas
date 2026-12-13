import ChaplyginBlowup.FiniteShiftedCoefficientTimeJets
import ChaplyginBlowup.AcousticFinitePressureMaterialJets
import ChaplyginBlowup.AcousticMassRawLeibniz
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! Estimate the actual pressure-minus-transport remainder from the
preceding order of the same acoustic drive. The second estimate
uses one high background factor with the fixed-order source bound. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Helmholtz Variational
local notation "μ" => (volume : Measure Space)
local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 23000000 in
theorem exists_finiteMaterialMomentum_timeJets_twoOrders_of_predecessor :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ μ}
      {hD : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ hD S F),
    ∀ (J : Fin 3 → TimeL2 T ScalarL2),
    (∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x) i) =ᵐ[μ] J i t) →
    ∀ (v : ℝ → Fin 3 → Space → ℂ)
      (hDv : ∀ t i j, MemLp (partialCoeff (axis i) (v t j)) ⊤ μ),
    (∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (v t j)) →
    let τ := timeMeasure T
    (∀ j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2) (τ.prod μ)) →
    (∀ j (l : List Space), l.length ≤ n-1 →
      MemLp (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2) ⊤ (τ.prod μ)) →
    ∀ (Q : Fin 3 → List Space → TimeL2 T L²c) (A : Fin 3 → ℝ → List Space → L²c)
      (H : Fin 3 → TimeL2 T L²c),
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, ∀ᵐ t ∂τ, H i t = (complexifySpatialL2.compLpL 2 τ (J i)) t-
      ∑ j, scalarCoefficientL2 (hDv t i j) (Q j [] t)) →
    ∀ {A₀ A₁ Q₀ Q₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
    (∀ j, ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n+1 → (A j t l : Space → ℂ) =ᵐ[μ] orderedDerivative l (v t j)) ∧
      HasSpatialWeakDerivativesTo (n+1) (A j t) ∧
      (∀ k ≤ b+1, spatialWordMaximum (A j t) k ≤ A₀) ∧
      (∀ k ≤ n+1, spatialWordMaximum (A j t) k ≤ A₁)) →
    (∀ j, ‖timeSpatialWordControl (Q j) b‖ ≤ Q₀) →
    (∀ j, ‖timeSpatialWordControl (Q j) n‖ ≤ Q₁) →
    ∃ V : Fin 3 → List Space → TimeL2 T L²c,
      (∀ i, V i [] = H i) ∧ (∀ i, HasTimeL2SpatialWeakDerivativesTo n (V i)) ∧
      (∀ i (I : List (Fin 3)), I.length ≤ b →
        ‖V i (I.map axis)‖ ≤ labelTimeSobolevNorm Y.gradient b+(2:ℝ)^b*K*(2*A₀*Q₀)) ∧
      ∀ i (I : List (Fin 3)), I.length ≤ n →
        ‖V i (I.map axis)‖ ≤ labelTimeSobolevNorm Y.gradient n+(2:ℝ)^n*K*(A₁*Q₀+A₀*Q₁) := by
  obtain ⟨K,hK,hProduct⟩ := exists_finite_complexShiftedCoefficient_timeJets_bound
  refine ⟨3*K,by positivity,?_⟩
  intro T κ b n hb hbn ρ hρ hD S F Y J hJ v hDv hVs τ hMeas hLow Q A H hQ hH
    A₀ A₁ Q₀ Q₁ hA₀ hA₁ hA hQ₀ hQ₁
  let L (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have hL (i : Fin 3) : ‖L i‖ ≤ 1 := by
    apply (L i).opNorm_le_bound zero_le_one
    intro x
    change ‖(x i : ℂ)‖ ≤ 1*‖x‖
    simpa only [Complex.norm_real,one_mul] using PiLp.norm_apply_le x i
  obtain ⟨Z,hZ₀,hZ,hZn⟩ := Y.exists_materialPressure_timeJets J hJ
  have hZB (i : Fin 3) {q : ℕ} (l : List (Fin 3)) (hl : l.length ≤ q) :
      ‖Z i (l.map axis)‖ ≤ labelTimeSobolevNorm Y.gradient q := by
    have hh : ‖Y.gradient (l.map axis)‖ ≤ labelTimeSobolevNorm Y.gradient q := by
      simpa only [List.ofFn_get] using
        (norm_weakWord_le_maximum Y.gradient l.get).trans (spatialWordMaximum_le_labelTimeSobolevNorm Y.gradient hl)
    exact (hZn i _).trans (((mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)).trans_eq (one_mul _)).trans hh)
  have step (q : ℕ) (hbq : b ≤ q) (hqn : q ≤ n) (C W : ℝ) (hC : 0 ≤ C)
      (hAc : ∀ j, ∀ᵐ t ∂τ, ∀ k ≤ q+1, spatialWordMaximum (A j t) k ≤ C)
      (hQW : ∀ j, ‖timeSpatialWordControl (Q j) q‖ ≤ W) (i : Fin 3) :
      ∃ V : List Space → TimeL2 T L²c, V [] = H i ∧ HasTimeL2SpatialWeakDerivativesTo q V ∧
        ∀ l : List (Fin 3), l.length ≤ q →
          ‖V (l.map axis)‖ ≤ labelTimeSobolevNorm Y.gradient q+(2:ℝ)^q*(3*K)*(C*Q₀+A₀*W) := by
    have hAc' (j : Fin 3) : ∀ᵐ t ∂τ,
        (∀ l : List Space, l.length ≤ q+1 → (A j t l : Space → ℂ) =ᵐ[μ] orderedDerivative l (v t j)) ∧
        HasSpatialWeakDerivativesTo (q+1) (A j t) ∧
        (∀ k ≤ b, spatialWordMaximum (A j t) k ≤ A₀) ∧
        (∀ k ≤ q+1, spatialWordMaximum (A j t) k ≤ C) := by
      filter_upwards [hA j,hAc j] with t ht hc
      exact ⟨fun l hl => ht.1 l (hl.trans (Nat.succ_le_succ hqn)),
        fun l e hl => ht.2.1 l e (hl.trans_le (Nat.succ_le_succ hqn)),
        fun r hr => ht.2.2.1 r (hr.trans (Nat.le_succ b)),hc⟩
    choose U hU hU₀ hUn using fun j : Fin 3 =>
      hProduct (m := q) (n := q) (mA := q+1) (by omega) hb hbq le_rfl (Nat.le_succ _)
        [i] (by simp) (by simp) (fun t => v t j) (A j) (Q j) (hVs j) (hMeas j)
        (fun l hl => hLow j _ (by simp only [List.length_append,List.length_map,List.length_singleton]; omega))
        ((hQ j).mono hqn) hA₀ hC (hAc' j)
    let E (l : List Space) := ∑ j,U j l
    let V := Z i-E
    have hUw (j : Fin 3) : ∀ᵐ t ∂τ, U j [] t = scalarCoefficientL2 (hDv t i j) (Q j [] t) := by
      filter_upwards [hU₀ j] with t ht
      change ∀ᵐ x ∂μ, U j [] t x = partialCoeff (axis i) (v t j) x * Q j [] t x at ht
      exact Lp.ext (Filter.EventuallyEq.trans ht (scalarCoefficientL2_ae (hDv t i j) (Q j [] t)).symm)
    have hV₀ : V [] = H i := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (Z i []) (E []),Lp.coeFn_fun_finsetSum Finset.univ (fun j => U j []),
        hH i,ae_all_iff.mpr hUw] with t hSub hSum hEq hRep
      change (Z i []-E []) t = H i t
      rw [show (Z i []-E []) t = Z i [] t-E [] t from hSub,
        show E [] t = ∑ j,U j [] t from hSum,hZ₀ i,hEq]
      exact congrArg (fun z : L²c => (complexifySpatialL2.compLpL 2 τ (J i)) t-z)
        (Finset.sum_congr rfl (fun j _ => hRep j))
    refine ⟨V,hV₀,((hZ i).mono hqn).sub (HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ U
      (fun j _ => hU j)),?_⟩
    intro l hl
    have hQL : 0 ≤ Q₀ := (norm_nonneg _).trans (hQ₀ 0)
    have hWL : 0 ≤ W := (norm_nonneg _).trans (hQW 0)
    refine (norm_sub_le _ _).trans (add_le_add (hZB i l hl) ?_)
    calc
      _ ≤ ∑ j,‖U j (l.map axis)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3,(2:ℝ)^q*K*(C*Q₀+A₀*W) := by
        apply Finset.sum_le_sum
        intro j _
        exact (hUn j l hl).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hK.le)
          (add_le_add (mul_le_mul_of_nonneg_left (hQ₀ j) hC) (mul_le_mul_of_nonneg_left (hQW j) hA₀.le))
          (by positivity) (by positivity))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num <;> ring
  choose U hU₀ hU hUn using fun i : Fin 3 =>
    step n hbn le_rfl A₁ Q₁ hA₁ (fun j => (hA j).mono fun _ ht => ht.2.2.2) hQ₁ i
  choose W hW₀ hW hWn using fun i : Fin 3 =>
    step b le_rfl hbn A₀ Q₀ hA₀.le (fun j => (hA j).mono fun _ ht => ht.2.2.1) hQ₀ i
  refine ⟨U,hU₀,hU,?_,hUn⟩
  intro i l hl
  have hlen : (l.map axis).length ≤ b := by simpa only [List.length_map] using hl
  rw [(hU i).eq_of_base (hW i) ((hU₀ i).trans (hW₀ i).symm) _ (hlen.trans hbn) hlen]
  convert hWn i l hl using 1 <;> ring

end ChaplyginBlowup.Acoustic
