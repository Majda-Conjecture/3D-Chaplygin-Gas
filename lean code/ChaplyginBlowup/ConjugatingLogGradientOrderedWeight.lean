import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.OrderedWordCommutatorIdentity
import ChaplyginBlowup.DerivativeWeight

/-! The logarithmic weight coefficient enters the lower row with one
spatial derivative. A fixed exponential allowance pays its ordered
derivatives at the common radius, uniformly in that radius. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12800000 in
theorem norm_orderedWordJet_conjugatingLogGradient_le_weight (a : ℝ) {R A r : ℝ}
    (hR : 1 ≤ R) (hA : 2 ≤ A) (hr : 1 ≤ r) (i : Fin 3) (l : ℕ) (x : Space) :
    ‖orderedWordJet axis (fun y => conjugatingLogGradient a R y i) x l‖ ≤ |a| * weight (l+1) A r := by
  let g := conjugatingLogGradient a R
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  let C := |a| * (2:ℝ)^((l+1)^2)
  let D (w : Fin l → Fin 3) := List.ofFn (axis ∘ w)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR₀
  have hOne : max (1:ℝ) R⁻¹ = 1 := max_eq_left ((inv_le_one₀ hR₀).mpr hR)
  have hD (w : Fin l → Fin 3) : ‖orderedDerivative (D w) (P ∘ g) x‖ ≤ C := by
    rw [orderedDerivative_map isOpen_univ (D w) P hg.contDiffOn (mem_univ x)]
    have he := norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR₀ (n := l)
      (List.ofFn w) (by simp) x
    have he' : ‖orderedDerivative (D w) g x‖ ≤ C := by
      simpa only [D,C,g,List.map_ofFn,hOne,one_pow,mul_one] using he
    exact (PiLp.norm_apply_le (orderedDerivative (D w) g x) i).trans he'
  have hN : ‖orderedWordJet axis (P ∘ g) x l‖ ≤ (Real.sqrt 3)^l*C := by
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [C]; positivity)).mp
    calc
      ‖orderedWordJet axis (P ∘ g) x l‖^2 = ∑ w, ‖orderedDerivative (D w) (P ∘ g) x‖^2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin l → Fin 3 => ℝ) _
      _ ≤ ∑ _w : Fin l → Fin 3, C^2 := sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hD w) 2
      _ = (3:ℝ)^l*C^2 := by
        simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      _ = ((Real.sqrt 3)^l*C)^2 := by
        have he : ((Real.sqrt 3)^l)^2 = (3:ℝ)^l := by
          rw [← pow_mul,Nat.mul_comm l 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
        exact (congrArg (fun y => y*C^2) he.symm).trans (mul_pow _ _ _).symm
  have hCount : (l+1)^2+l ≤ 2*(l+1)^16 := by
    have hl : 1 ≤ l+1 := by omega
    have h2 : (l+1)^2 ≤ (l+1)^16 := pow_le_pow_right' hl (by decide)
    have h1 : l+1 ≤ (l+1)^16 := by
      simpa only [pow_one] using (pow_le_pow_right' hl (by decide : 1 ≤ 16))
    omega
  have hCountReal : (((l+1)^2+l:ℕ):ℝ) ≤ A*((l+1:ℕ):ℝ)^16 := by
    have he : (((l+1)^2+l:ℕ):ℝ) ≤ 2*((l+1:ℕ):ℝ)^16 := by exact_mod_cast hCount
    exact he.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have hPower : (2:ℝ)^((l+1)^2+l) ≤ Real.exp (A*((l+1:ℕ):ℝ)^16) := by
    have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    calc
      _ ≤ (Real.exp 1)^((l+1)^2+l) := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp (↑((l+1)^2+l:ℕ)) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr hCountReal
  have hW : Real.exp (A*((l+1:ℕ):ℝ)^16) ≤ weight (l+1) A r := by
    unfold weight
    apply le_mul_of_one_le_left (Real.exp_nonneg _)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr)
      (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (l+1)))
  change ‖orderedWordJet axis (P ∘ g) x l‖ ≤ |a| * weight (l+1) A r
  refine hN.trans ?_
  calc
    (Real.sqrt 3)^l*C ≤ (2:ℝ)^l*C := by
      apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _) (by dsimp only [C]; positivity)
      exact (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).mpr (by norm_num)
    _ = |a| * (2:ℝ)^((l+1)^2+l) := by dsimp only [C]; rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPower.trans hW) (abs_nonneg _)

end ChaplyginBlowup.Acoustic
