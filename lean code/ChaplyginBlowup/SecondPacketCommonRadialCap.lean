import ChaplyginBlowup.SecondPacketCompletedFromClosedParent
import ChaplyginBlowup.SecondPacketPrescribedExact
import ChaplyginBlowup.PreparedPacketCommonParentRadialBudget

/-! Choose the first child's radial cap from the two low-order tolerances
of the second packet before selecting a first child or a retained order. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic Helmholtz

theorem exists_second_packet_common_radial_cap
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQ : 0 < Qmax)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) :
    let εmean := secondPacketPrefixRadialTolerance basis bLin hLin
    let εsolver := secondPacketNewtonRadialTolerance basis hi hk₀ hQ.le bLin bStar hLin
    ∃ (ε : ℝ) (cap : Ioc (0:ℝ) 1), 0 < ε ∧ ε ≤ εsolver ∧ ε^(4/3:ℝ) ≤ Qmax ∧
      3*(cap:ℝ) ≤ annularDensityThreshold*(1/2)/4 ∧
      21*(3*(cap:ℝ)) ≤ min (min εmean 1) ε := by
  intro εmean εsolver
  have hMean : 0 < min εmean 1 :=
    lt_min (secondPacketPrefixRadialTolerance_pos basis bLin hLin) zero_lt_one
  have hSolver : 0 < εsolver :=
    secondPacketNewtonRadialTolerance_pos basis hi hk₀ hQ.le bLin bStar hLin
  let ε := min εsolver (Qmax^(3/4:ℝ))
  let δ₀ := min (annularDensityThreshold*(1/2)/4) (min (min εmean 1) (ε/2)/7)
  have ⟨hε,solver,power,hδ,allow⟩ :=
    preparedPacket_commonParentRadialBudget (D := 2) (ν := 1/2)
      (by norm_num : (0:ℝ) < 1/2) hMean hSolver hQ
  have seven : max (2:ℝ) (3*2+(1/2)*2) = 7 := by norm_num
  rw [seven] at hδ allow
  change 0 < δ₀ at hδ
  let cap : Ioc (0:ℝ) 1 := ⟨min 1 (δ₀/9),lt_min zero_lt_one (by positivity),min_le_left _ _⟩
  have capLe : (cap:ℝ) ≤ δ₀/9 := min_le_right _ _
  have paid := allow (δ := 9*(cap:ℝ)) (mul_nonneg (by norm_num) cap.property.1.le)
    (show 9*(cap:ℝ) ≤ δ₀ by linarith only [capLe])
  change 0 < ε at hε
  have density := paid.1
  have mean := paid.2.1
  have correction : 7*(9*(cap:ℝ)) ≤ ε/2 := paid.2.2.2
  exact ⟨ε,cap,hε,solver,power,by linarith only [density,cap.property.1],
    le_min (by linarith only [mean]) (by linarith only [correction,hε])⟩

/-- The cap for the selected first layer at the manuscript inverse constants.
Half of the common cap is kept for the radial increment of the second layer. -/
def secondPacketReservedCap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) (bLin bStar : ℕ) (hLin : 5 ≤ bLin) :
    Ioc (0:ℝ) 1 :=
  let c := (exists_second_packet_common_radial_cap basis (by norm_num : 1 ≤ (2:ℝ))
    (by norm_num : (0:ℝ) < 1/32) (zero_lt_one : (0:ℝ) < 1) bLin bStar hLin).choose_spec.choose
  ⟨(c:ℝ)/2, by linarith only [c.property.1], by linarith only [c.property.2]⟩

/-- The same low-order tolerances cover every radial budget up to twice the
one spent on the selected first layer. The Newton tolerance is chosen once. -/
theorem secondPacketReservedCap_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) (bLin bStar : ℕ) (hLin : 5 ≤ bLin) :
    let εmean := secondPacketPrefixRadialTolerance basis bLin hLin
    let εsolver := secondPacketNewtonRadialTolerance basis (by norm_num : 1 ≤ (2:ℝ))
      (by norm_num : (0:ℝ) < 1/32) (zero_le_one : (0:ℝ) ≤ 1) bLin bStar hLin
    let cap := secondPacketReservedCap basis bLin bStar hLin
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εsolver ∧ ε^(4/3:ℝ) ≤ 1 ∧
      ∀ δ : ℝ, δ ≤ 6*(cap:ℝ) →
        δ ≤ annularDensityThreshold*(1/2)/4 ∧ 21*δ ≤ min (min εmean 1) ε := by
  intro εmean εsolver cap
  let common := exists_second_packet_common_radial_cap basis (by norm_num : 1 ≤ (2:ℝ))
    (by norm_num : (0:ℝ) < 1/32) (zero_lt_one : (0:ℝ) < 1) bLin bStar hLin
  let c := common.choose_spec.choose
  obtain ⟨hε,solver,power,density,both⟩ := common.choose_spec.choose_spec
  have reserve : 6*(cap:ℝ) = 3*(c:ℝ) := by
    change 6*((c:ℝ)/2) = 3*(c:ℝ)
    ring
  refine ⟨common.choose,hε,solver,power,?_⟩
  intro δ hδ
  have bound := hδ.trans_eq reserve
  exact ⟨bound.trans density,(mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 21)).trans both⟩

end ChaplyginBlowup.Seed
