import ChaplyginBlowup.FourthPacketParentBounds
import ChaplyginBlowup.OuterInductiveFeedbackBudget
import ChaplyginBlowup.PositivePacketSeedClockCurvature

/-! Finite radial and upper Hessian budgets on the clock of the original
manuscript seed. A single Mach threshold pays every finite partial sum. -/

noncomputable section
open Set Filter Finset
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic Helmholtz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Keep the measured startup reserve and add the radial costs of the finite prefix. -/
def positivePacketRadialBudget (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) (μ z S δ : ℝ) (n : ℕ) : ℝ :=
  fourthPacketRadialBudget basis bLin bStar hLin μ δ 1+
    ∑ j ∈ range n, outerRadialClockCharge (5*(2*(64*Real.exp 6+1)+3)) z (S/μ) j

/-- The signed pressure allowance already spent by a finite prefix. -/
def positivePacketCurvatureBudget (μ z S : ℝ) (n : ℕ) : ℝ :=
  1/2+S^2*(∑ j ∈ range n, outerPositivePacketHessianCharge μ z j)

theorem positivePacketRadialBudget_succ (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) (μ z S δ : ℝ) (n : ℕ) :
    positivePacketRadialBudget basis bLin bStar hLin μ z S δ (n+1) =
      positivePacketRadialBudget basis bLin bStar hLin μ z S δ n+
        outerRadialClockCharge (5*(2*(64*Real.exp 6+1)+3)) z (S/μ) n := by
  simp only [positivePacketRadialBudget,sum_range_succ,add_assoc]

theorem positivePacketCurvatureBudget_succ (μ z S : ℝ) (n : ℕ) :
    positivePacketCurvatureBudget μ z S (n+1) =
      positivePacketCurvatureBudget μ z S n+S^2*outerPositivePacketHessianCharge μ z n := by
  simp only [positivePacketCurvatureBudget,sum_range_succ,mul_add,add_assoc]

/-- On every nested positive window the same initial choice pays the density
test, both analytic inverse tests, and the one-sided curvature test. -/
theorem eventually_positive_packet_seed_clock_budgets
    (basis : OrthonormalBasis ι ℝ AcousticFibre) (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {S : ℝ}, S ∈ Icc (0:ℝ) 1 → ∀ n : ℕ,
        let d := positivePacketRadialBudget basis bLin bStar hLin μ z S δ n
        fourthPacketRadialBudget basis bLin bStar hLin μ δ 1 ≤ d ∧
        0 ≤ d ∧ d ≤ annularDensityThreshold*(1/2)/4 ∧
        21*d ≤ min (min (secondPacketPrefixRadialTolerance basis bLin hLin) 1)
          (secondPacketReservedCap_spec basis bLin bStar hLin).choose ∧
        positivePacketCurvatureBudget μ z S n ≤ 1 := by
  let cap := secondPacketReservedCap basis bLin bStar hLin
  let K := 5*(2*(64*Real.exp 6+1)+3)
  have hK : 0 < K := by unfold K; positivity
  have hH := outerPacketHessianCostForGradient_pos outerPacketVelocityGradientCost_pos.le
  filter_upwards [self_mem_nhdsWithin,
    eventually_outer_inductive_feedback_with_reserves hD hK hH (zero_lt_one : (0:ℝ) < 1)
      (by norm_num : (1:ℝ)/2 < 1),eventually_second_packet_radial_increment_le cap (δ+2)]
    with μ positive sums affordable
  intro z S hS n d
  have hμ : 0 < μ := positive
  have paid := sums hS n
  have radialCost := paid.1
  rw [sub_zero,one_mul] at radialCost
  have radialNon : 0 ≤ ∑ j ∈ range n, outerRadialClockCharge K z (S/μ) j := by
    apply sum_nonneg
    intro j _
    unfold outerRadialClockCharge
    positivity [Real.rpow_nonneg (div_nonneg hS.1 hμ.le) (3/4:ℝ)]
  have old : 0 ≤ fourthPacketRadialBudget basis bLin bStar hLin μ δ 1 := by
    exact add_nonneg (mul_nonneg (by norm_num) cap.property.1.le)
      (mul_nonneg (add_nonneg hδ zero_le_one) (sq_nonneg μ))
  have grows : fourthPacketRadialBudget basis bLin bStar hLin μ δ 1 ≤ d := le_add_of_nonneg_right radialNon
  have allPaid : d ≤ 6*(cap:ℝ) := by
    change 3*(cap:ℝ)+(δ+1)*μ^2+_ ≤ _
    linarith only [radialCost,affordable]
  obtain ⟨density,inverses⟩ := (secondPacketReservedCap_spec basis bLin bStar hLin).choose_spec.2.2.2 d allPaid
  refine ⟨grows,old.trans grows,density,inverses,?_⟩
  simpa only [positivePacketCurvatureBudget,Finset.mul_sum,outerCurvatureClockCharge,
    outerPositivePacketHessianCharge,outerPacketSignedHessianCostForGradient] using paid.2.2

end ChaplyginBlowup.Seed
