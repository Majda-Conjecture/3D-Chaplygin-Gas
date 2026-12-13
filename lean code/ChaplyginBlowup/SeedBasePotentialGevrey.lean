import ChaplyginBlowup.SeedRadialBaseCutoff

/-! The actual seed potential is uniformly Gevrey in the parameter X.
Its quadratic factor is estimated on the fixed cutoff support. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed

private theorem seedBaseMatrix_norm_le {X : ℝ} (hX : 2 ≤ X) : ‖baseMatrix X‖ ≤ 2 := by
  let q := (X^2)⁻¹
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hX))
  let e : Space := !₂[1,0,q]
  have hEq : e = axis 0+q • axis 2 := by
    ext i
    fin_cases i <;> simp [e,axis,PiLp.smul_apply,PiLp.add_apply]
  have he : ‖e‖ ≤ 2 := calc
    _ = ‖axis 0+q • axis 2‖ := congrArg norm hEq
    _ ≤ ‖axis 0‖+‖q • axis 2‖ := norm_add_le _ _
    _ = 1+q := by simp [norm_smul,Real.norm_of_nonneg hq,axis,PiLp.norm_single]
    _ ≤ 2 := by linarith
  apply opNorm_le_bound _ (by norm_num)
  intro x
  change ‖x 1 • e‖ ≤ 2*‖x‖
  rw [norm_smul,mul_comm 2]
  exact mul_le_mul (PiLp.norm_apply_le x 1) he (norm_nonneg _) (norm_nonneg _)

private theorem seedLinear_jet (L : Space →L[ℝ] ℝ) (x : Space) (hx : ‖x‖ ≤ 2)
    {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (L : Space → ℝ) x‖ ≤ 2*C*(n.factorial:ℝ)^2 := by
  cases n with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hle := (L.le_of_opNorm_le hL x).trans (mul_le_mul_of_nonneg_left hx hC)
      simpa only [Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,mul_comm C 2] using hle
  | succ n =>
      rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (L : Space → ℝ) = fun _ => L from
        funext fun _ => L.fderiv]
      cases n with
      | zero =>
          rw [norm_iteratedFDeriv_zero]
          have hle : C ≤ 2*C*(Nat.factorial 1:ℝ)^2 := by norm_num; linarith only [hC]
          exact hL.trans hle
      | succ n =>
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
          positivity

private theorem pointwiseGevrey_product {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : Space) {A B R S : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hF : ∀ n, ‖iteratedFDeriv ℝ n f x‖ ≤ A*R^n*(n.factorial:ℝ)^2)
    (hG : ∀ n, ‖iteratedFDeriv ℝ n g x‖ ≤ B*S^n*(n.factorial:ℝ)^2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y*g y) x‖ ≤ A*B*(R+S)^n*(n.factorial:ℝ)^2 := by
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (n.choose i:ℝ)*‖iteratedFDeriv ℝ i f x‖*‖iteratedFDeriv ℝ (n-i) g x‖ ≤
        (R^i*S^(n-i)*(n.choose i:ℝ))*(A*B*(n.factorial:ℝ)^2) := by
    have hsum : i+(n-i) = n := by have := Finset.mem_range.mp hi; omega
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add i (n-i)
    rw [hsum] at hd
    have hfac : (i.factorial:ℝ)*((n-i).factorial:ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) hd
    calc
      _ ≤ n.choose i*(A*R^i*(i.factorial:ℝ)^2)*(B*S^(n-i)*((n-i).factorial:ℝ)^2) := by
        gcongr
        · exact hF _
        · exact hG _
      _ = (R^i*S^(n-i)*(n.choose i:ℝ))*(A*B*((i.factorial:ℝ)*((n-i).factorial:ℝ))^2) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ _ := norm_iteratedFDeriv_mul_le hf hg x (mod_cast le_top)
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.sum_mul,← add_pow]; ring

set_option maxHeartbeats 4500000 in
private theorem seedQuadraticPotential_jet {X : ℝ} (hX : 2 ≤ X)
    (x : Space) (hx : ‖x‖ ≤ 2) (i : Fin 3) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (VectorPotential.linearPotential (baseMatrix X) i) x‖ ≤
      16*(2:ℝ)^n*(n.factorial:ℝ)^2 := by
  let P (k : Fin 3) := (EuclideanSpace.proj k : Space →L[ℝ] ℝ)
  let Q (k : Fin 3) := (P k).comp (baseMatrix X)
  have hP (k : Fin 3) : ‖P k‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun y => by
    simpa only [P,PiLp.proj_apply,one_mul] using PiLp.norm_apply_le y k
  have hQ (k : Fin 3) : ‖Q k‖ ≤ 2 :=
    ((P k).opNorm_comp_le _).trans ((mul_le_mul (hP k) (seedBaseMatrix_norm_le hX)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  let F (j k : Fin 3) (y : Space) := P j y*Q k y
  have hF (j k : Fin 3) : ContDiff ℝ ∞ (F j k) := (P j).contDiff.mul (Q k).contDiff
  have hJ (j k : Fin 3) : ‖iteratedFDeriv ℝ n (F j k) x‖ ≤ 8*(2:ℝ)^n*(n.factorial:ℝ)^2 := by
    have h₁ (r : ℕ) : ‖iteratedFDeriv ℝ r (P j : Space → ℝ) x‖ ≤ 2*(1:ℝ)^r*(r.factorial:ℝ)^2 := by
      simpa only [one_pow,mul_one] using seedLinear_jet (P j) x hx zero_le_one (hP j) r
    have h₂ (r : ℕ) : ‖iteratedFDeriv ℝ r (Q k : Space → ℝ) x‖ ≤ 4*(1:ℝ)^r*(r.factorial:ℝ)^2 := by
      simpa only [one_pow,mul_one,show (2:ℝ)*2 = 4 by norm_num]
        using seedLinear_jet (Q k) x hx zero_le_two (hQ k) r
    convert pointwiseGevrey_product (P j).contDiff (Q k).contDiff x (by norm_num) (by norm_num)
      zero_le_one zero_le_one h₁ h₂ n using 1 <;> norm_num [F]
  let f := F (i+1) (i+2)
  let g := F (i+2) (i+1)
  have hn : (n:WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hf : ContDiffAt ℝ n f x := ((hF _ _).contDiffAt).of_le hn
  have hg : ContDiffAt ℝ n g x := ((hF _ _).contDiffAt).of_le hn
  change ‖iteratedFDeriv ℝ n (fun y => (-1/3:ℝ) • (f y-g y)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.sub hg),fun_iteratedFDeriv_sub_apply hf hg,norm_smul]
  have hBound := (norm_sub_le _ _).trans (add_le_add (hJ (i+1) (i+2)) (hJ (i+2) (i+1)))
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num [Real.norm_eq_abs])).trans
    (hBound.trans_eq (by ring))

theorem exists_seedLocalPotential_gevrey_uniform :
    ∃ A R : ℝ, 0 ≤ A ∧ 0 < R ∧ ∀ X : ℝ, 2 ≤ X → ∀ (i : Fin 3) (n : ℕ) (x : Space),
      ‖iteratedFDeriv ℝ n (fun y => seedBaseCutoff y*VectorPotential.linearPotential (baseMatrix X) i y) x‖ ≤
        A*R^n*(n.factorial:ℝ)^2 := by
  obtain ⟨A,R,hA,hR,hχ⟩ := seedBaseCutoff_gevrey.estimates
  refine ⟨A*16,R+2,by positivity,by positivity,?_⟩
  intro X hX i n x
  by_cases hx : ‖x‖ ≤ 2
  · exact pointwiseGevrey_product seedBaseCutoff_gevrey.smooth (VectorPotential.contDiff_linearPotential _ _)
      x hA (by norm_num) hR zero_le_two (fun j => hχ j x) (fun j => seedQuadraticPotential_jet hX x hx i j) n
  · have hN : ∀ᶠ y in 𝓝 x, 2 < ‖y‖ :=
      continuous_norm.continuousAt.tendsto (Ioi_mem_nhds (lt_of_not_ge hx))
    have hZ : (fun y => seedBaseCutoff y*VectorPotential.linearPotential (baseMatrix X) i y) =ᶠ[𝓝 x]
        (0 : Space → ℝ) := by
      filter_upwards [hN] with y hy
      have h : (2:ℝ)^2 ≤ ‖y‖^2 := pow_le_pow_left₀ (by norm_num) hy.le 2
      simp only [seedBaseCutoff_zero (by linarith only [h]),zero_mul,Pi.zero_apply]
    rw [(hZ.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero,Pi.zero_apply,norm_zero]; positivity
    | succ n =>
        change ‖iteratedFDeriv ℝ (n+1) (fun _ : Space => (0:ℝ)) x‖ ≤ _
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
        positivity

end ChaplyginBlowup.Seed
