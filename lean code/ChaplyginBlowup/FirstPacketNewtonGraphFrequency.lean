import ChaplyginBlowup.FirstPacketActualParentLogTime
import ChaplyginBlowup.FirstPacketActualParentLowParameter
import ChaplyginBlowup.OuterPacketQuarterFrequencyBudget

/-! The enlargement of the actual derivative class and the two graph
frequency gates are paid before choosing Mach. The new packet uses
its own logarithmic scale, distinct from the retained parent's scale. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The same derivative-class enlargement costs a fixed multiple of z
on the original parent schedule. -/
theorem exists_first_packet_newton_derivative_cost_at_scale
    {Rm L Cf Cw Cder Cprofile : ℝ} (hRm : 0 < Rm) (hL : 1 ≤ L)
    (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) (hCder : 0 ≤ Cder) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {μ T U : ℝ}, 0 < μ → μ ≤ 1 → 0 ≤ T →
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let G := 1+(1+Rm)*Real.log (X^L)
      7 ≤ X → T ≤ 6*X^(-(498:ℝ))/μ → U ≤ Cprofile*z →
      max U (1+Cder*(1+Real.log (1+T)+Cf*G+Cw*G)) ≤ E*z := by
  let Cg := 1+4*(1+Rm)*L
  refine ⟨max 1 (max Cprofile (1+Cder*(2+Cf+Cw)*Cg)),le_max_left _ _,?_⟩
  intro μ T U hμ hμ₁ hT X z G hX hWindow hU
  have scale : 1 ≤ X ∧ 1 ≤ z ∧ z^4 = X := by
    have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 7).trans hX
    refine ⟨hx,Real.one_le_rpow hx (by norm_num),?_⟩
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hx)]
    norm_num
  have logs : 1 ≤ G ∧ G ≤ Cg*z ∧ Real.log (1+T) ≤ G :=
    ⟨le_add_of_nonneg_right (mul_nonneg (by linarith only [hRm])
      (Real.log_nonneg (Real.one_le_rpow scale.1 (zero_le_one.trans hL)))),
      first_packet_logarithmic_scale_le hRm.le (zero_le_one.trans hL) scale.2.1 scale.2.2,
      first_packet_parent_log_time_le_scale hμ hμ₁ hRm hL hT hX hWindow⟩
  have pay : 1+Cder*(1+Real.log (1+T)+Cf*G+Cw*G) ≤ (1+Cder*(2+Cf+Cw)*Cg)*z := by
    calc
      _ ≤ 1+Cder*((2+Cf+Cw)*G) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by nlinarith only [logs.1,logs.2.2]) hCder)
      _ ≤ 1+Cder*((2+Cf+Cw)*(Cg*z)) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logs.2.1
          (show 0 ≤ 2+Cf+Cw from by positivity)) hCder)
      _ ≤ z+Cder*((2+Cf+Cw)*(Cg*z)) := add_le_add scale.2.1 le_rfl
      _ = _ := by ring
  exact max_le (hU.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans scale.2.1)))
    (pay.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans scale.2.1)))

/-- A single threshold pays both graph gates at the manuscript's actual
first outer frequency. The logarithm is that of this new packet. -/
theorem exists_first_packet_newton_graph_frequency_gates (Dgraph E : ℝ) (hD : 0 ≤ Dgraph) :
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ z ≥ z₀,
      let freq := outerLayerFrequency z 0
      let G := 1+Real.log freq
      1 ≤ freq ∧ 1 ≤ G ∧ Real.log freq ≤ G ∧
      ∀ U : ℝ, U ≤ E*z → Dgraph*U ≤ Real.log freq ∧ (2:ℝ)^30*67*U ≤ G := by
  let C := max (Dgraph*E) ((2:ℝ)^30*67*E)
  obtain ⟨z₀,hz₀,pay⟩ := exists_outer_packet_quarter_frequency_budget C 1 zero_lt_one
  refine ⟨z₀,hz₀,?_⟩
  intro z hz freq G
  obtain ⟨hY,hFreq,hCost,_⟩ := pay z hz 0
  have raw : 1 ≤ freq ∧ C*z ≤ Real.log freq := by
    have hYf : Real.exp (outerFastScale z 0^(3/2:ℝ)/4) ≤ freq :=
      (show Real.exp (outerFastScale z 0^(3/2:ℝ)/4) ≤
          Real.exp (outerFastScale z 0^(3/2:ℝ)/4)^4 from by
        simpa only [pow_one] using pow_le_pow_right₀ hY (by decide : 1 ≤ (4:ℕ))).trans_eq hFreq
    have hExp : Real.exp (C*z) ≤ freq := hCost.trans hYf
    exact ⟨(one_le_pow₀ hY).trans_eq hFreq,
      by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (C*z)) hExp⟩
  refine ⟨raw.1,le_add_of_nonneg_right (Real.log_nonneg raw.1),le_add_of_nonneg_left zero_le_one,?_⟩
  intro U hU
  have payScalar {D : ℝ} (hD : 0 ≤ D) (hDE : D*E ≤ C) : D*U ≤ Real.log freq := by
    calc
      _ ≤ D*(E*z) := mul_le_mul_of_nonneg_left hU hD
      _ = (D*E)*z := (mul_assoc _ _ _).symm
      _ ≤ C*z := mul_le_mul_of_nonneg_right hDE (zero_le_two.trans (hz₀.trans hz))
      _ ≤ _ := raw.2
  exact ⟨payScalar hD (le_max_left _ _),
    (payScalar (by positivity) (le_max_right _ _)).trans (le_add_of_nonneg_left zero_le_one)⟩

/-- The fixed graph thresholds hold for all sufficiently small Mach
numbers, after the finite order and its costs have been fixed. -/
theorem eventually_first_packet_newton_graph_frequency_gates
    {D Dgraph E : ℝ} (hD : 0 < D) (hGraph : 0 ≤ Dgraph) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      let freq := outerLayerFrequency z 0
      let G := 1+Real.log freq
      1 ≤ freq ∧ 1 ≤ G ∧ Real.log freq ≤ G ∧
      ∀ U : ℝ, U ≤ E*z → Dgraph*U ≤ Real.log freq ∧ (2:ℝ)^30*67*U ≤ G := by
  obtain ⟨z₀,_hz₀,pay⟩ := exists_first_packet_newton_graph_frequency_gates Dgraph E hGraph
  exact (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD))).eventually
      (eventually_ge_atTop z₀)).mono fun μ hμ => pay _ hμ

end ChaplyginBlowup.Seed
