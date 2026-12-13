import ChaplyginBlowup.SymmetricSlabEnergy

/-! Comparing two genuine time trajectories driven by the same forcing. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

namespace SymmetricSlabCoefficients

variable {T : ℝ}

def HasEnergyEquation (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (F : TimeL2 T L²) (u : H1 (E := L²) T) (du : ℝ → Fin 3 → L²) (e : TimeL2 T L²) : Prop :=
  ∀ᵐ t ∂timeMeasure T,
    let w := (u : Graph T L²).fst t
    w ∈ W ∧ (∀ i, IsSpatialWeakDerivative (axis i) w (du t i)) ∧
      (u : Graph T L²).snd t =
        W.starProjection ((∑ i, S.principalOperator t i (du t i)) + S.lower t w + F t) + e t

set_option maxHeartbeats 4100000 in
theorem norm_trace_sub_le (S : SymmetricSlabCoefficients T K)
    (W : Submodule ℝ L²) [CompleteSpace W] (hT : 0 < T)
    (F : TimeL2 T L²) {u v : H1 (E := L²) T}
    {du dv : ℝ → Fin 3 → L²} {e₁ e₂ : TimeL2 T L²}
    (hu : S.HasEnergyEquation W F u du e₁) (hv : S.HasEnergyEquation W F v dv e₂) :
    ‖trace hT u - trace hT v‖ ≤ Real.sqrt (Real.exp ((2*S.energyGrowth+1)*T)) *
      (‖trace hT u (leftEndpoint hT.le) - trace hT v (leftEndpoint hT.le)‖ + ‖e₁-e₂‖) := by
  let w := u-v
  let L := 2*S.energyGrowth+1
  let C := Real.sqrt (Real.exp (L*T))
  let a := ‖trace hT u (leftEndpoint hT.le) - trace hT v (leftEndpoint hT.le)‖
  let b := ‖e₁-e₂‖
  have hFst : ((w : H1 (E := L²) T) : Graph T L²).fst =
      (u : Graph T L²).fst - (v : Graph T L²).fst := rfl
  have hSnd : ((w : H1 (E := L²) T) : Graph T L²).snd =
      (u : Graph T L²).snd - (v : Graph T L²).snd := rfl
  have hU := S.trace_norm_sq_of_projected_energy W hT w (e₁-e₂) (by
    rw [hFst,hSnd]
    filter_upwards [hu,hv,Lp.coeFn_sub (u : Graph T L²).fst (v : Graph T L²).fst,
      Lp.coeFn_sub (u : Graph T L²).snd (v : Graph T L²).snd,Lp.coeFn_sub e₁ e₂]
      with t hut hvt ha hb he
    intro _
    have ha' : ((u : Graph T L²).fst - (v : Graph T L²).fst) t =
        (u : Graph T L²).fst t - (v : Graph T L²).fst t := ha
    have hb' : ((u : Graph T L²).snd - (v : Graph T L²).snd) t =
        (u : Graph T L²).snd t - (v : Graph T L²).snd t := hb
    have he' : (e₁-e₂) t = e₁ t - e₂ t := he
    rw [ha',hb',he']
    refine ⟨fun i => du t i - dv t i,W.sub_mem hut.1 hvt.1,
      fun i => (hut.2.1 i).sub (hvt.2.1 i),?_⟩
    rw [hut.2.2,hvt.2.2]
    simp only [map_sub,Finset.sum_sub_distrib,map_add]
    abel)
  have hw : trace hT w = trace hT u - trace hT v := map_sub (trace hT) u v
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hCa : 0 ≤ C * (a+b) := mul_nonneg hc (add_nonneg ha hb)
  refine (ContinuousMap.norm_le _ hCa).mpr fun t => ?_
  have h := hU t
  rw [hw] at h
  have htL : 0 ≤ L := by dsimp only [L]; linarith only [S.energyGrowth_nonneg]
  have hExp : Real.exp (L*(t:ℝ)) ≤ C^2 := (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left t.property.2 htL)).trans_eq (Real.sq_sqrt (Real.exp_pos _).le).symm
  apply (sq_le_sq₀ (norm_nonneg _) hCa).mp
  calc
    _ ≤ Real.exp (L*(t:ℝ)) * (a^2+b^2) := h
    _ ≤ C^2 * (a^2+b^2) := mul_le_mul_of_nonneg_right hExp (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ (C*(a+b))^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ha hb]) (sq_nonneg _)

end SymmetricSlabCoefficients

end ChaplyginBlowup
