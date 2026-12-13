import ChaplyginBlowup.OuterCurvatureBudget

/-! Common seed-clock bounds for the radial and signed-curvature payments
in the finite-stage induction, on the scopes of (6.5). -/

noncomputable section

open Filter Finset Set
open scoped Topology

namespace ChaplyginBlowup.Acoustic

/-- Charge for both radial moments on the original physical seed clock. -/
def outerRadialClockCharge (C z T : ℝ) (j : ℕ) : ℝ :=
  (1+T^(3/4:ℝ))*(C*Real.exp (-(1/2:ℝ)*outerFastScale z j))

/-- Charge for the signed slow enthalpy Hessian on the original slow clock. -/
def outerCurvatureClockCharge (C μ z S : ℝ) (j : ℕ) : ℝ :=
  S^2*(C*(1+μ⁻¹^2)*Real.exp (-(outerFastScale z j)))

/-- On one choice of the initial scale, the charges of every finite prefix
fit both reserves. The clock factors are the physical and slow seed clocks
used when reading the actual radial and Hessian increments. -/
theorem eventually_outer_inductive_feedback_budget {D Crad Chess δrad δhess : ℝ}
    (hD : 0 ≤ D) (hR : 0 < Crad) (hH : 0 < Chess) (hδr : 0 < δrad) (hδh : 0 < δhess) :
    ∀ᶠ x : ℝ in atTop,
      let μ := x^(-D)
      let z := x^(1/4:ℝ)
      ∀ {S : ℝ}, S ∈ Icc (0:ℝ) 1 → ∀ n : ℕ,
        (∑ j ∈ range n, outerRadialClockCharge Crad z (S/μ) j) ≤ δrad*μ^2 ∧
        (∑ j ∈ range n, outerCurvatureClockCharge Chess μ z S j) ≤ δhess := by
  have radial := eventually_outer_exponential_tail_polynomial_budget (r := 1/4) (b := 1/2)
    (by norm_num) (by norm_num) (div_pos hδr (mul_pos zero_lt_two hR)) (3*D)
  have curvature := eventually_outer_hessian_mach_budget (b := 1) zero_lt_one (div_pos hδh hH) hD
  filter_upwards [eventually_ge_atTop (1:ℝ),radial,curvature] with x hx rr hh
  intro μ z S hS n
  have hx₀ := zero_lt_one.trans_le hx
  have hμ : 0 < μ := Real.rpow_pos_of_pos hx₀ _
  have tPos : 0 ≤ S/μ := div_nonneg hS.1 hμ.le
  have time : S/μ ≤ x^D := by
    rw [show μ = (x^D)⁻¹ from Real.rpow_neg hx₀.le D, div_inv_eq_mul]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx₀.le _) hS.2
  have power : (S/μ)^(3/4:ℝ) ≤ x^D := calc
    _ ≤ (x^D)^(3/4:ℝ) := Real.rpow_le_rpow tPos time (by norm_num)
    _ ≤ (x^D)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hx hD) (by norm_num)
    _ = _ := Real.rpow_one _
  have factor : 1+(S/μ)^(3/4:ℝ) ≤ 2*x^D := by linarith only [power,Real.one_le_rpow hx hD]
  let e (j : ℕ) := Real.exp (-(1/2:ℝ)*outerFastScale z j)
  have finiteSum : (∑ j ∈ range n, e j) ≤ ∑' j, e j :=
    rr.1.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
  have hSquare : μ^2 = (x^(2*D))⁻¹ := by
    dsimp only [μ]
    rw [← Real.rpow_natCast (x^(-D)) 2,← Real.rpow_mul hx₀.le,
      show -D*(↑(2:ℕ):ℝ) = -(2*D) by push_cast; ring,Real.rpow_neg hx₀.le]
  refine ⟨?_,?_⟩
  · change (∑ j ∈ range n, (1+(S/μ)^(3/4:ℝ))*(Crad*e j)) ≤ _
    rw [← mul_sum,← mul_sum]
    calc
      _ ≤ (2*x^D)*(Crad*(∑' j, e j)) := mul_le_mul factor
        (mul_le_mul_of_nonneg_left finiteSum hR.le)
        (mul_nonneg hR.le (sum_nonneg (fun _ _ => Real.exp_nonneg _))) (by positivity)
      _ ≤ δrad*μ^2 := by
        rw [hSquare,← div_eq_mul_inv]
        apply (le_div_iff₀ (Real.rpow_pos_of_pos hx₀ _)).mpr
        calc
          _ = (2*Crad)*((x^D*x^(2*D))*(∑' j, e j)) := by ring
          _ = (2*Crad)*(x^(3*D)*(∑' j, e j)) := by rw [← Real.rpow_add hx₀]; ring_nf
          _ ≤ δrad := ((lt_div_iff₀' (mul_pos zero_lt_two hR)).mp rr.2).le
  · let a (j : ℕ) := Real.exp (-(outerFastScale z j))
    have summable : Summable a := by simpa only [a,z,neg_one_mul] using hh.1
    have complete : (1+μ⁻¹^2)*(∑' j, a j) < δhess/Chess := by
      simpa only [a,μ,z,neg_one_mul] using hh.2
    have paid : Chess*((1+μ⁻¹^2)*(∑ j ∈ range n, a j)) ≤ δhess :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (summable.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)) (by positivity)) hH.le).trans
        ((lt_div_iff₀' hH).mp complete).le
    have hS₂ : S^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hS.1 hS.2 2
    simp only [outerCurvatureClockCharge, mul_assoc]
    change (∑ j ∈ range n, S^2*(Chess*((1+μ⁻¹^2)*a j))) ≤ _
    rw [← mul_sum,← mul_sum,← mul_sum]
    exact (mul_le_of_le_one_left (by positivity) hS₂).trans paid

/-- Uniform headroom for the two finite induction budgets, stated at the
same fixed Mach number as the packet construction. The radial increment
also retains its small-Mach factor on this clock. -/
theorem eventually_outer_inductive_feedback_with_reserves
    {D Crad Chess radialBase radialLimit curvatureBase : ℝ}
    (hD : 0 < D) (hR : 0 < Crad) (hH : 0 < Chess)
    (radial : radialBase < radialLimit) (curvature : curvatureBase < 1) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
    ∀ {S : ℝ}, S ∈ Icc (0:ℝ) 1 → ∀ n : ℕ,
      (∑ j ∈ range n, outerRadialClockCharge Crad z (S/μ) j) ≤ (radialLimit-radialBase)*μ^2 ∧
      radialBase+(∑ j ∈ range n, outerRadialClockCharge Crad z (S/μ) j) ≤ radialLimit ∧
      curvatureBase+(∑ j ∈ range n, outerCurvatureClockCharge Chess μ z S j) ≤ 1 := by
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have reserve := eventually_outer_inductive_feedback_budget hD.le hR hH (sub_pos.mpr radial) (sub_pos.mpr curvature)
  have one : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,one,grow.eventually reserve] with μ positive small paid
  intro z S hS n
  have hμ : 0 < μ := positive
  have same : (μ^(-1/D))^(-D) = μ := by
    rw [← Real.rpow_mul hμ.le,show (-1/D)*(-D) = 1 by field_simp [hD.ne'],Real.rpow_one]
  obtain ⟨a,b⟩ := paid hS n
  simp only [same] at a b
  have square : μ^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hμ.le small 2
  have core := a.trans (mul_le_of_le_one_right (sub_nonneg.mpr radial.le) square)
  exact ⟨a,by linarith only [core],by linarith only [b]⟩

/-- Pay the actual first radial increment from the slack above the seed
envelope. The same Mach choice retains the positive-layer radial and
signed curvature reserves on the original seed clock. -/
theorem eventually_outer_inductive_feedback_with_initial_radial_increment
    {D Crad Chess seedBudget firstCost radialBase radialLimit curvatureBase : ℝ}
    (hD : 0 < D) (hR : 0 < Crad) (hH : 0 < Chess) (hFirst : 0 ≤ firstCost)
    (seedSlack : seedBudget < radialBase) (radial : radialBase < radialLimit)
    (curvature : curvatureBase < 1) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
    ∀ {S : ℝ}, S ∈ Icc (0:ℝ) 1 →
      seedBudget+firstCost*μ^2 ≤ radialBase+outerRadialClockCharge Crad z (S/μ) 0 ∧
      ∀ n : ℕ,
        (∑ j ∈ range n, outerRadialClockCharge Crad z (S/μ) j) ≤ (radialLimit-radialBase)*μ^2 ∧
        radialBase+(∑ j ∈ range n, outerRadialClockCharge Crad z (S/μ) j) ≤ radialLimit ∧
        curvatureBase+(∑ j ∈ range n, outerCurvatureClockCharge Chess μ z S j) ≤ 1 := by
  let margin := (radialBase-seedBudget)/(firstCost+1)
  have hMargin : 0 < margin := div_pos (sub_pos.mpr seedSlack) (add_pos_of_nonneg_of_pos hFirst zero_lt_one)
  have window : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ min 1 margin :=
    nhdsWithin_le_nhds (Iic_mem_nhds (lt_min zero_lt_one hMargin))
  filter_upwards [self_mem_nhdsWithin,window,
    eventually_outer_inductive_feedback_with_reserves hD hR hH radial curvature] with μ positive small paid
  intro z S hS
  have hμ : 0 < μ := positive
  have power : μ^2 ≤ μ := by
    rw [pow_two]
    exact mul_le_of_le_one_right hμ.le (small.trans (min_le_left _ _))
  have gain : firstCost*μ^2 ≤ radialBase-seedBudget := calc
    _ ≤ firstCost*μ := mul_le_mul_of_nonneg_left power hFirst
    _ ≤ μ*(firstCost+1) := by nlinarith only [hμ.le]
    _ ≤ _ := (le_div_iff₀ (add_pos_of_nonneg_of_pos hFirst zero_lt_one)).mp
      (small.trans (min_le_right _ _))
  have charge : 0 ≤ outerRadialClockCharge Crad z (S/μ) 0 := by
    unfold outerRadialClockCharge
    positivity [Real.rpow_nonneg (div_nonneg hS.1 hμ.le) (3/4:ℝ)]
  exact ⟨by linarith only [gain,charge],paid hS⟩

end ChaplyginBlowup.Acoustic
