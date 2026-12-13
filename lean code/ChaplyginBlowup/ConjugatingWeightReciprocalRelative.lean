import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.AcousticWeakWeight
import ChaplyginBlowup.OrderedCoefficientInverse
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! Relative derivatives of the spatial conjugating weight and its
reciprocal. Both signs use the same logarithmic-gradient estimate. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Newtonian

set_option maxHeartbeats 10000000 in
theorem norm_orderedDerivative_conjugatingWeight_relative_le
    {a R : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (n : ℕ) (I : List (Fin 3)) (hI : I.length ≤ n) (x : Space) :
    ‖orderedDerivative (I.map axis) (conjugatingWeight a R) x‖ ≤
      (2:ℝ)^(4*(n+1)^3)*‖conjugatingWeight a R x‖ := by
  let η := conjugatingWeight a R
  let g := conjugatingLogGradient a R
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hη := conjugatingWeight_contDiff a R
  have hg := conjugatingLogGradient_contDiff a hRp
  let L (i : Fin 3) : Space →L[ℝ] ℝ := innerSL ℝ (axis i)
  have hL (i : Fin 3) (x : Space) : L i x = x i := by
    simp only [L,innerSL_apply_apply]
    rw [real_inner_comm,inner_axis]
  have hLnorm (i : Fin 3) (x : Space) : ‖L i x‖ ≤ ‖x‖ := by
    simp only [L,innerSL_apply_apply]
    simpa only [show ‖axis i‖ = 1 by simp [axis,PiLp.norm_single],one_mul] using
      norm_inner_le_norm (𝕜 := ℝ) (axis i) x
  have hEq (i : Fin 3) : directional (axis i) η = fun y => (L i (g y)) • η y := by
    funext y
    change fderiv ℝ (conjugatingWeight a R) y (axis i) = _
    rw [conjugatingWeight_fderiv_apply,inner_axis,hL]
    simp only [g,η,smul_eq_mul]
    ring
  have hG (n : ℕ) (i : Fin 3) (J : List (Fin 3)) (hJ : J.length ≤ n) (y : Space) :
      ‖orderedDerivative (J.map axis) (L i ∘ g) y‖ ≤ (2:ℝ)^((n+1)^2+1) := by
    rw [orderedDerivative_map isOpen_univ _ (L i) hg.contDiffOn (mem_univ y)]
    refine (hLnorm i _).trans ((norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hRp J hJ y).trans ?_)
    rw [max_eq_left (inv_le_one_of_one_le₀ hR),one_pow,mul_one,pow_succ]
    exact mul_le_mul_of_nonneg_right (show |a| ≤ 2 by linarith only [ha]) (by positivity) |>.trans_eq (mul_comm _ _)
  have hCount (M : ℝ) (items : List ℝ) (h : ∀ v ∈ items, ‖v‖ ≤ M) :
      ‖items.sum‖ ≤ (items.length:ℝ)*M := by
    induction items with
    | nil => simp
    | cons v l ih =>
      rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (norm_add_le _ _).trans
        ((add_le_add (h v List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))).trans_eq
          (add_comm _ _))
  have hBound (k : ℕ) (J : List (Fin 3)) (hJ : J.length ≤ k) (y : Space) :
      ‖orderedDerivative (J.map axis) η y‖ ≤ (2:ℝ)^(4*(k+1)^3)*‖η y‖ := by
    induction k generalizing J y with
    | zero =>
      obtain rfl : J = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hJ)
      change ‖η y‖ ≤ (2:ℝ)^(4*(0+1)^3)*‖η y‖
      exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
    | succ k ih =>
      by_cases hOld : J.length ≤ k
      · refine (ih J hOld y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) (norm_nonneg _))
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by omega) 3
      · have hNe : J ≠ [] := by intro h; simp [h] at hOld
        obtain ⟨J,i,rfl⟩ : ∃ l i, J = l++[i] :=
          ⟨J.dropLast,J.getLast hNe,(List.dropLast_append_getLast hNe).symm⟩
        have hJk : J.length = k := by simp only [List.length_append,List.length_singleton] at hJ hOld; omega
        have hRep : orderedDerivative ((J++[i]).map axis) η y =
            ((derivativePartitions (J.map axis)).map fun p =>
              orderedDerivative p.1 (L i ∘ g) y • orderedDerivative p.2 η y).sum := by
          rw [List.map_append,List.map_singleton,orderedDerivative_append_eq]
          change orderedDerivative (J.map axis) (directional (axis i) η) y = _
          rw [hEq i]
          exact orderedDerivative_smul_eq_partitionSum _ ((L i).contDiff.comp hg) hη y
        rw [hRep]
        have hWord (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ derivativePartitions J) :
            ‖orderedDerivative (p.1.map axis) (L i ∘ g) y • orderedDerivative (p.2.map axis) η y‖ ≤
              ((2:ℝ)^((k+1)^2+1)*(2:ℝ)^(4*(k+1)^3))*‖η y‖ := by
          have hlen := derivativePartitions_length hp
          rw [norm_smul, mul_assoc]
          exact mul_le_mul (hG k i p.1 (by omega) y) (ih p.2 (by omega) y) (norm_nonneg _) (by positivity)
        have hN := hCount (((2:ℝ)^((k+1)^2+1)*(2:ℝ)^(4*(k+1)^3))*‖η y‖)
          ((derivativePartitions (J.map axis)).map fun p =>
            orderedDerivative p.1 (L i ∘ g) y • orderedDerivative p.2 η y) (by
              intro v hv
              rw [derivativePartitions_map,List.map_map] at hv
              obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
              exact hWord p hp)
        simp only [List.length_map,derivativePartitions_card,hJk,Nat.cast_pow,Nat.cast_ofNat] at hN
        have hCub (t : ℕ) : (t+1)^3 = t^3+3*t^2+3*t+1 := by ring
        have hExp : k+((k+1)^2+1)+4*(k+1)^3 ≤ 4*(k+1+1)^3 := by
          rw [hCub (k+1)]
          omega
        calc
          _ ≤ (2:ℝ)^k*(((2:ℝ)^((k+1)^2+1)*(2:ℝ)^(4*(k+1)^3))*‖η y‖) := hN
          _ = (2:ℝ)^(k+((k+1)^2+1)+4*(k+1)^3)*‖η y‖ := by simp only [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hExp) (norm_nonneg _)
  exact hBound n I hI x

theorem norm_orderedDerivative_conjugatingWeight_reciprocal_relative_le
    {a R : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (n : ℕ) (I : List (Fin 3)) (hI : I.length ≤ n) (x : Space) :
    ‖orderedDerivative (I.map axis) (fun y => (conjugatingWeight a R y)⁻¹) x‖ ≤
      (2:ℝ)^(4*(n+1)^3)*‖(conjugatingWeight a R x)⁻¹‖ := by
  have h : |(-a)| ≤ (3:ℝ)/2 := by simpa only [abs_neg,abs_of_nonneg ha] using ha'
  rw [← funext (conjugatingWeight_neg_eq_inv a R),← conjugatingWeight_neg_eq_inv a R x]
  exact norm_orderedDerivative_conjugatingWeight_relative_le h hR n I hI x

end ChaplyginBlowup.Acoustic
