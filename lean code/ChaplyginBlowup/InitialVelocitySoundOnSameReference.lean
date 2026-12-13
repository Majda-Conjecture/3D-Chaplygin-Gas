import ChaplyginBlowup.InitialFourierBoundOnPointwiseLimit

/-! Proposition 6.6 and Section 7. Read the initial Fourier estimate on the
specified physical limit. The velocities use the Euclidean norm of their
three component norms, as in the bound for the actual packet increments. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace ChaplyginBlowup.Seed
open Sobolev

set_option maxHeartbeats 1600000 in
/-- Transfer the seed budget and the sum of the actual velocity and sound
increments to the same reference initial trace, with coefficient one on the sum.
The individual densities can tend to a nonzero constant at spatial infinity. -/
theorem initial_velocity_and_sound_on_same_physical_reference
    {s p v₀ c₀ packetCap : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (layers : ℕ → Flow) (w : Flow)
    (seedV : ∀ i : Fin 3, HasNormAtMost s (fun x => (layers 0).v 0 x i) v₀)
    (seedC : HasNormAtMost s (fun x => ((layers 0).ρ 0 x)⁻¹-1) c₀)
    (converges : ∀ x, Tendsto (fun n => (layers n).v 0 x) atTop (𝓝 (w.v 0 x)) ∧
      Tendsto (fun n => (layers n).ρ 0 x) atTop (𝓝 (w.ρ 0 x)))
    (pos : ∀ x, w.ρ 0 x ≠ 0)
    (V G : ℕ → Fin 3 → SpatialL2) (P g : ℕ → SpatialL2)
    (readsV : ∀ n i, (V n i : Space → ℂ) =ᵐ[volume] fun x =>
      ((((layers (n+1)).v 0 x-(layers n).v 0 x) i : ℝ) : ℂ))
    (weightV : ∀ n i, IsWeightedTransform p (V n i) (G n i))
    (readsC : ∀ n, (P n : Space → ℂ) =ᵐ[volume] fun x =>
      ((((layers (n+1)).ρ 0 x)⁻¹-((layers n).ρ 0 x)⁻¹ : ℝ) : ℂ))
    (weightC : ∀ n, IsWeightedTransform p (P n) (g n))
    (summable : Summable (fun n => Real.sqrt (∑ i, ‖G n i‖^2)+‖g n‖))
    (bound : (∑' n, (Real.sqrt (∑ i, ‖G n i‖^2)+‖g n‖)) ≤ packetCap) :
    ∃ (U H : Fin 3 → SpatialL2) (u h : SpatialL2),
      (∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((w.trace.v x i : ℝ) : ℂ)) ∧
      (∀ i, IsWeightedTransform s (U i) (H i)) ∧
      ((u : Space → ℂ) =ᵐ[volume] fun x => (((w.trace.ρ x)⁻¹-1 : ℝ) : ℂ)) ∧
      IsWeightedTransform s u h ∧ Real.sqrt (∑ i, ‖H i‖^2)+‖h‖ ≤ 3*v₀+c₀+packetCap := by
  let packet (n : ℕ) : Space := WithLp.toLp 2 fun i => ‖G n i‖
  have packet_norm (n : ℕ) : ‖packet n‖ = Real.sqrt (∑ i, ‖G n i‖^2) := by
    simp only [PiLp.norm_eq_of_L2,packet,norm_norm]
  have velocitySum : Summable (fun n => ‖packet n‖) :=
    summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [packet_norm]; exact le_add_of_nonneg_right (norm_nonneg _))
  have soundSum : Summable (fun n => ‖g n‖) := summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have componentSum (i : Fin 3) : Summable (fun n => ‖G n i‖) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).summable velocitySum.of_norm
  have velocity (i : Fin 3) : HasNormAtMost s (fun x => w.v 0 x i)
      (v₀+∑' n, ‖G n i‖) := by
    have delta := hasNormAtMost_of_pointwise_initial_fourier_sum hs hsp
      (fun n x => (layers n).v 0 x i) (fun x => w.v 0 x i)
      (fun n => V n i) (fun n => G n i) (fun n => readsV n i) (fun n => weightV n i)
      (componentSum i) (fun _ => le_rfl) (.of_forall fun x =>
        ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.tendsto _).comp (converges x).1)
    have sumEq : (fun x => (layers 0).v 0 x i + (w.v 0 x i - (layers 0).v 0 x i)) =
        (fun x => w.v 0 x i) := by funext x; abel
    rw [← sumEq]
    exact (seedV i).add delta
  have sound : HasNormAtMost s (fun x => (w.ρ 0 x)⁻¹-1) (c₀+∑' n, ‖g n‖) := by
    have delta := hasNormAtMost_of_pointwise_initial_fourier_sum hs hsp
      (fun n x => ((layers n).ρ 0 x)⁻¹) (fun x => (w.ρ 0 x)⁻¹) P g readsC weightC
      soundSum (fun _ => le_rfl) (.of_forall fun x => (converges x).2.inv₀ (pos x))
    have sumEq : (fun x => (((layers 0).ρ 0 x)⁻¹-1) + ((w.ρ 0 x)⁻¹-((layers 0).ρ 0 x)⁻¹)) =
        (fun x => (w.ρ 0 x)⁻¹-1) := by funext x; abel
    rw [← sumEq]
    exact seedC.add delta
  choose U H readV hatV capV using velocity
  obtain ⟨u,h,readC,hatC,capC⟩ := sound
  refine ⟨U,H,u,h,readV,hatV,readC,hatC,?_⟩
  have seedNonneg : 0 ≤ v₀ := by
    obtain ⟨_,h',_,_,cap⟩ := seedV 0
    exact (norm_nonneg h').trans cap
  let start : Space := WithLp.toLp 2 fun _ => v₀
  let cumulative : Space := start + ∑' n, packet n
  have components (i : Fin 3) : cumulative i = v₀+∑' n, ‖G n i‖ :=
    congrArg (v₀+·) ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).map_tsum velocitySum.of_norm)
  have matrix : Real.sqrt (∑ i, ‖H i‖^2) ≤ ‖cumulative‖ := by
    rw [PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((capV i).trans ((components i).symm.le.trans (le_abs_self _))) _)
  have startCost : ‖start‖ ≤ 3*v₀ := by
    rw [PiLp.norm_eq_of_L2]
    simp only [start,Real.norm_of_nonneg seedNonneg,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [sq_nonneg v₀]
  have sumCost : (∑' n, ‖packet n‖)+(∑' n, ‖g n‖) ≤ packetCap := by
    rw [← velocitySum.tsum_add soundSum]
    simpa only [packet_norm] using bound
  have velCost := matrix.trans ((norm_add_le _ _).trans
    (add_le_add startCost (norm_tsum_le_tsum_norm velocitySum)))
  linarith only [velCost,capC,sumCost]

end ChaplyginBlowup.Seed
