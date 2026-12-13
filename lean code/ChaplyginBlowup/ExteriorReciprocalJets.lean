import ChaplyginBlowup.OrderedCoefficientInverse
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Vanishing ordered Sobolev derivatives of the actual reciprocal
density perturbation used for the exterior Cauchy datum. -/

noncomputable section

open Filter Set MeasureTheory Finset ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Gluing

private theorem tendsto_eLpNorm_mul_zero_of_uniform_bound
    (a b : ℕ → Space → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ᶠ k in atTop, ∀ x, ‖a k x‖ ≤ C)
    (hb : Tendsto (fun k => eLpNorm (b k) 2 (volume : Measure Space)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => a k x*b k x) 2 (volume : Measure Space)) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun k => ENNReal.ofReal C*eLpNorm (b k) 2 (volume : Measure Space))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto 0).comp hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [ha] with k hk
  calc
    _ ≤ eLpNorm (C • b k) 2 (volume : Measure Space) := by
      apply eLpNorm_mono
      intro x
      change ‖a k x*b k x‖ ≤ ‖C*b k x‖
      simp only [norm_mul,Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hk x) (norm_nonneg _)
    _ = _ := by rw [eLpNorm_const_smul,Real.enorm_of_nonneg hC]

set_option maxHeartbeats 8000000 in
/-- The reciprocal perturbation has vanishing spatial Sobolev jets
whenever the actual density perturbation does. The lower density bound
is common to the entire family. -/
theorem reciprocal_density_perturbation_jets_tendsto_zero
    (ρ : ℕ → Space → ℝ) {d : ℝ} (hd : 0 < d) (hPositive : ∀ k x, d ≤ ρ k x)
    (hSmooth : ∀ k, ContDiff ℝ ∞ (ρ k))
    (hBounded : ∀ l : List Space, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, ∀ x, ‖orderedDerivative l (ρ k) x‖ ≤ C)
    (hDensity : ∀ l : List Space, Tendsto
      (fun k => eLpNorm (orderedDerivative l (fun x => ρ k x-1)) 2 (volume : Measure Space)) atTop (𝓝 0)) :
    ∀ l : List Space, Tendsto
      (fun k => eLpNorm (orderedDerivative l (fun x => (ρ k x)⁻¹-1)) 2 (volume : Measure Space)) atTop (𝓝 0) := by
  let g (k : ℕ) (x : Space) := ρ k x-1
  let u (k : ℕ) (x : Space) := (ρ k x)⁻¹-1
  have hPos (k : ℕ) (x : Space) : 0 < ρ k x := hd.trans_le (hPositive k x)
  have hg (k : ℕ) : ContDiff ℝ ∞ (g k) := (hSmooth k).sub contDiff_const
  have hu (k : ℕ) : ContDiff ℝ ∞ (u k) :=
    ((hSmooth k).inv (fun x => (hPos k x).ne')).sub contDiff_const
  have hCont {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (l : List Space) :
      Continuous (orderedDerivative l f) :=
    continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn).continuousOn
  have hMain (n : ℕ) : ∀ l : List Space, l.length = n →
      Tendsto (fun k => eLpNorm (orderedDerivative l (u k)) 2 (volume : Measure Space)) atTop (𝓝 0) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hn
      let Q := commutatorPartitions l
      let term (i : Fin Q.length) (k : ℕ) (x : Space) :=
        orderedDerivative (Q.get i).1 (ρ k) x*orderedDerivative (Q.get i).2 (u k) x
      let sumTerm (k : ℕ) (x : Space) := ∑ i, term i k x
      have hTerm (i : Fin Q.length) :
          Tendsto (fun k => eLpNorm (term i k) 2 (volume : Measure Space)) atTop (𝓝 0) := by
        have hlt : (Q.get i).2.length < n := by
          rw [← hn]
          exact commutatorPartitions_right_length (List.get_mem Q i)
        obtain ⟨C,hC,hb⟩ := hBounded (Q.get i).1
        exact tendsto_eLpNorm_mul_zero_of_uniform_bound
          (fun k => orderedDerivative (Q.get i).1 (ρ k))
          (fun k => orderedDerivative (Q.get i).2 (u k))
          hC hb (ih _ hlt _ rfl)
      have htCont (i : Fin Q.length) (k : ℕ) : Continuous (term i k) :=
        (hCont (hSmooth k) _).mul (hCont (hu k) _)
      have hsCont (k : ℕ) : Continuous (sumTerm k) := continuous_finsetSum _ (fun i _ => htCont i k)
      have hSum : Tendsto (fun k => eLpNorm (sumTerm k) 2 (volume : Measure Space)) atTop (𝓝 0) := by
        have H : Tendsto (fun k => ∑ i, eLpNorm (term i k) 2 (volume : Measure Space)) atTop (𝓝 0) := by
          simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ => hTerm i)
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
          (Eventually.of_forall fun _ => bot_le)
        refine Eventually.of_forall fun k => ?_
        have he := eLpNorm_sum_le (μ := (volume : Measure Space)) (s := univ) (f := fun i => term i k)
          (fun i _ => (htCont i k).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2)
        have hFn : sumTerm k = ∑ i, term i k := funext fun x => by simp only [sumTerm,Finset.sum_apply]
        rw [hFn]
        exact he
      have hRhs : Tendsto (fun k => eLpNorm
          (fun x => -(orderedDerivative l (g k) x+sumTerm k x)) 2 (volume : Measure Space)) atTop (𝓝 0) := by
        have hUpper : Tendsto (fun k =>
            eLpNorm (orderedDerivative l (g k)) 2 (volume : Measure Space) +
            eLpNorm (sumTerm k) 2 volume) atTop (𝓝 0) := by simpa only [add_zero] using (hDensity l).add hSum
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
          (Eventually.of_forall fun _ => bot_le)
        refine Eventually.of_forall fun k => ?_
        apply le_trans (eLpNorm_mono (g := orderedDerivative l (g k)+sumTerm k) fun x => ?_)
          (eLpNorm_add_le (hCont (hg k) l).aestronglyMeasurable (hsCont k).aestronglyMeasurable (by norm_num))
        simp only [Pi.add_apply,norm_neg,le_refl]
      have hAlgebra (k : ℕ) (x : Space) : orderedDerivative l (u k) x =
          (ρ k x)⁻¹ * (-(orderedDerivative l (g k) x+sumTerm k x)) := by
        have hMul : (fun y => ρ k y • u k y) = fun y => -(g k y) := by
          funext y
          change ρ k y*((ρ k y)⁻¹-1) = -(ρ k y-1)
          rw [mul_sub,mul_inv_cancel₀ (hPos k y).ne',mul_one,neg_sub]
        have hNeg := orderedDerivative_map isOpen_univ l
          (-(ContinuousLinearMap.id ℝ ℝ)) (hg k).contDiffOn (mem_univ x)
        change orderedDerivative l (fun y => -(g k y)) x = -orderedDerivative l (g k) x at hNeg
        have hList : (Q.map fun p => orderedDerivative p.1 (ρ k) x*orderedDerivative p.2 (u k) x).sum =
            sumTerm k x := by
          have he : List.ofFn (fun i : Fin Q.length => term i k x) =
              Q.map (fun p => orderedDerivative p.1 (ρ k) x*orderedDerivative p.2 (u k) x) := by
            simpa only [List.map_ofFn,List.ofFn_get,Function.comp_def,term] using
              (List.map_ofFn (f := Q.get) (g := fun p => orderedDerivative p.1 (ρ k) x*orderedDerivative p.2 (u k) x)).symm
          rw [← he,List.sum_ofFn]
        have h := orderedDerivative_smul_eq_partitionSum l (hSmooth k) (hu k) x
        rw [hMul,hNeg] at h
        rw [sum_derivativePartitions_principalTerm (F := fun a b => orderedDerivative a (ρ k) x • orderedDerivative b (u k) x)] at h
        simp only [orderedDerivative,smul_eq_mul] at h
        change -orderedDerivative l (g k) x = ρ k x*orderedDerivative l (u k) x + _ at h
        rw [show ((commutatorPartitions l).map fun p =>
          orderedDerivative p.1 (ρ k) x*orderedDerivative p.2 (u k) x).sum = sumTerm k x from hList] at h
        have hEq : ρ k x*orderedDerivative l (u k) x =
            -(orderedDerivative l (g k) x+sumTerm k x) := by linarith only [h]
        calc
          _ = (ρ k x)⁻¹*(ρ k x*orderedDerivative l (u k) x) := by
            rw [← mul_assoc,inv_mul_cancel₀ (hPos k x).ne',one_mul]
          _ = _ := by rw [hEq]
      have hInv : ∀ᶠ k in atTop, ∀ x, ‖(ρ k x)⁻¹‖ ≤ d⁻¹ := Eventually.of_forall fun k x => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hPos k x).le)]
        exact inv_anti₀ hd (hPositive k x)
      have hFun (k : ℕ) : orderedDerivative l (u k) = fun x => (ρ k x)⁻¹ * (-(orderedDerivative l (g k) x+sumTerm k x)) :=
        funext (hAlgebra k)
      simpa only [hFun] using tendsto_eLpNorm_mul_zero_of_uniform_bound
        (fun k x => (ρ k x)⁻¹) (fun k x => -(orderedDerivative l (g k) x+sumTerm k x))
        (inv_nonneg.mpr hd.le) hInv hRhs
  exact fun l => hMain l.length l rfl

end ChaplyginBlowup.Gluing
