import ChaplyginBlowup.CoupledRadialContraction

/-! The force bound at the fixed point gives the same square-root time
factor for the acoustic trace and for the rescaled displacement. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic TimeSobolev

set_option maxHeartbeats 7500000 in
theorem coupled_energy_bound_of_radial_cost {T C κ a : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hκ : 0 < κ) (haT : a ≤ C*T)
    {B : ℝ → ℝ} (hB : AEStronglyMeasurable B (volume.restrict (Ioi 0)))
    {ρ : SpaceTime → ℝ} (F G : MassSlabL2 T ρ) (y z : TimeL2 T (Lp Space 2 (volume : Measure Space)))
    (hy : ‖y‖ ≤ (a/κ)*‖G‖) (hz : ‖z‖ ≤ a*‖y‖)
    {M A C₀ C₁ D X₀ X : ℝ≥0∞} :
    let μ := volume.restrict (Ioi (0:ℝ))
    let r := (ENNReal.ofReal T)^(1/2:ℝ)
    let n := eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ
    let J := ENNReal.ofReal (C/κ)
    let L := ENNReal.ofReal C
    let K := 2*(1+M*C₀)
    n ≤ 1 → ‖F‖ₑ ≤ D →
    X₀ ≤ C₀*r*D →
    ‖G‖ₑ ≤ 2*(‖F‖ₑ+M*eLpNorm B 2 μ*X₀) →
    X ≤ C₁*(r*D+A*(eLpNorm B 2 μ*‖y‖ₑ+eLpNorm (fun t => B t^2) 2 μ*‖z‖ₑ)) →
    ‖G‖ₑ ≤ K*D ∧
    ‖y‖ₑ ≤ (J*K)*r^2*D ∧
    X ≤ (C₁*(1+A*J*(1+L)*K))*r*D := by
  intro μ r n J L K hn hF hBase hG hX
  obtain ⟨_,hb,hd⟩ := radial_coupling_budget (T := T) hB
  have hb' : r*eLpNorm B 2 μ ≤ 1 := (show r*eLpNorm B 2 μ ≤ n from hb).trans hn
  have hr : r^2 = ENNReal.ofReal T := by
    dsimp only [r]
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have hrs : r^3 = (ENNReal.ofReal T)^(3/2:ℝ) := by
    dsimp only [r]
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have hd' : r^3*eLpNorm (fun t => B t^2) 2 μ ≤ 1 := by
    rw [hrs]
    exact (show _ ≤ n^2 from hd).trans (by simpa only [one_pow] using pow_le_pow_left' hn 2)
  have hG' : ‖G‖ₑ ≤ K*D := calc
    _ ≤ 2*(D+M*eLpNorm B 2 μ*(C₀*r*D)) :=
      hG.trans (mul_le_mul' le_rfl (add_le_add hF (mul_le_mul' le_rfl hBase)))
    _ = 2*(D+(M*C₀*D)*(r*eLpNorm B 2 μ)) := by ac_rfl
    _ ≤ 2*(D+(M*C₀*D)*1) :=
      mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hb'))
    _ = K*D := by
      rw [mul_one]
      dsimp only [K]
      rw [mul_assoc (2:ℝ≥0∞),add_mul,one_mul]
  have hyT : a/κ ≤ (C/κ)*T :=
    (div_le_iff₀ hκ).2 (haT.trans_eq (by field_simp))
  have hy' : ‖y‖ₑ ≤ J*r^2*‖G‖ₑ := by
    rw [hr]
    have h := ENNReal.ofReal_le_ofReal (hy.trans (mul_le_mul_of_nonneg_right hyT (norm_nonneg G)))
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ C/κ),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (C/κ)*T),ofReal_norm,J] using h
  have hz' : ‖z‖ₑ ≤ L*r^2*‖y‖ₑ := by
    rw [hr]
    have h := ENNReal.ofReal_le_ofReal (hz.trans (mul_le_mul_of_nonneg_right haT (norm_nonneg y)))
    simpa only [ENNReal.ofReal_mul hC,ENNReal.ofReal_mul (mul_nonneg hC hT.le),
      ofReal_norm,L] using h
  have hy₀ : ‖y‖ₑ ≤ (J*K)*r^2*D := (hy'.trans (mul_le_mul' le_rfl hG')).trans_eq (by ac_rfl)
  have hCost : eLpNorm B 2 μ*‖y‖ₑ+eLpNorm (fun t => B t^2) 2 μ*‖z‖ₑ ≤
      J*(1+L)*K*r*D := by
    calc
      _ ≤ eLpNorm B 2 μ*((J*K)*r^2*D)+
          eLpNorm (fun t => B t^2) 2 μ*(L*r^2*((J*K)*r^2*D)) :=
        add_le_add (mul_le_mul' le_rfl hy₀) (mul_le_mul' le_rfl (hz'.trans (mul_le_mul' le_rfl hy₀)))
      _ = (J*K*r*D)*(r*eLpNorm B 2 μ)+
          (J*K*L*r*D)*(r^3*eLpNorm (fun t => B t^2) 2 μ) := by
        simp only [pow_succ,pow_zero,one_mul]
        ac_rfl
      _ ≤ (J*K*r*D)*1+(J*K*L*r*D)*1 :=
        add_le_add (mul_le_mul' le_rfl hb') (mul_le_mul' le_rfl hd')
      _ = _ := by simp only [mul_one,mul_add,add_mul,one_mul,mul_assoc]; ac_rfl
  refine ⟨hG',hy₀,?_⟩
  exact (hX.trans (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hCost)))).trans_eq
    (by simp only [mul_add,add_mul,one_mul,mul_assoc])

end ChaplyginBlowup.Acoustic
