import ChaplyginBlowup.SeedBasePotentialGevrey

/-! Differentiating the actual localized potential gives a uniform
Gevrey bound on the physical seed base velocity. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed

theorem seed_fullFactorial_shift (n : ℕ) :
    ((n+1).factorial:ℝ)^2 ≤ (4:ℝ)^n*(n.factorial:ℝ)^2 := by
  have hN (j : ℕ) : j+1 ≤ 2^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      omega
  have h : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast hN n
  have h₂ : ((n:ℝ)+1)^2 ≤ (4:ℝ)^n := calc
    _ ≤ ((2:ℝ)^n)^2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hfac : ((n+1).factorial:ℝ) = ((n:ℝ)+1)*(n.factorial:ℝ) := by
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [hfac,mul_pow]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem exists_seedBaseField_coordinateGevrey_uniform :
    ∃ A R : ℝ, 0 ≤ A ∧ 0 < R ∧ ∀ X : ℝ, 2 ≤ X → ∀ (i : Fin 3) (n : ℕ) (x : Space),
      ‖iteratedFDeriv ℝ n (fun y => seedBaseField X y i) x‖ ≤
        A*R^n*(n.factorial:ℝ)^2 := by
  obtain ⟨A,R,hA,hR,hJet⟩ := exists_seedLocalPotential_gevrey_uniform
  refine ⟨2*A*R,4*R,by positivity,by positivity,?_⟩
  intro X hX i n x
  let ψ (k : Fin 3) (y : Space) := seedBaseCutoff y*VectorPotential.linearPotential (baseMatrix X) k y
  let F (j k : Fin 3) := VectorPotential.partialDerivative (ψ j) k
  have hs (j : Fin 3) : ContDiff ℝ ∞ (ψ j) :=
    seedBaseCutoff_gevrey.smooth.mul (VectorPotential.contDiff_linearPotential _ _)
  have hf (j k : Fin 3) : ContDiff ℝ ∞ (F j k) :=
    VectorPotential.contDiff_partialDerivative _ (hs j) k
  have hWord (j k : Fin 3) :
      ‖iteratedFDeriv ℝ n (F j k) x‖ ≤ A*R^(n+1)*((n+1).factorial:ℝ)^2 := by
    have hDiff : ContDiff ℝ ∞ (fderiv ℝ (ψ j)) := (hs j).fderiv_right (by simp)
    have h := norm_iteratedFDeriv_clm_apply_const (x := x) (c := axis k) (n := n) hDiff.contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    rw [show ‖axis k‖ = 1 from by simp [axis,PiLp.norm_single],one_mul,norm_iteratedFDeriv_fderiv] at h
    exact h.trans (hJet X hX j (n+1) x)
  have he : (fun y => seedBaseField X y i) = fun y => F (i+2) (i+1) y-F (i+1) (i+2) y := by
    ext y
    exact VectorPotential.curl_apply ψ y i
  have hn : (n:WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  rw [he,fun_iteratedFDeriv_sub_apply ((hf _ _).contDiffAt.of_le hn) ((hf _ _).contDiffAt.of_le hn)]
  calc
    _ ≤ A*R^(n+1)*((n+1).factorial:ℝ)^2+A*R^(n+1)*((n+1).factorial:ℝ)^2 :=
      (norm_sub_le _ _).trans (add_le_add (hWord (i+2) (i+1)) (hWord (i+1) (i+2)))
    _ = (2*A*R*R^n)*((n+1).factorial:ℝ)^2 := by rw [pow_succ]; ring
    _ ≤ (2*A*R*R^n)*((4:ℝ)^n*(n.factorial:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (seed_fullFactorial_shift n) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end ChaplyginBlowup.Seed
