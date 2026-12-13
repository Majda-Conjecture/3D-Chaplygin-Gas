import ChaplyginBlowup.LagrangianChangeOfVariables
import Mathlib.Topology.MetricSpace.Contracting

/-! The actual force iteration uses the mass L² space. Its contraction
factor is quadratic in the common radial smallness parameter. -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

theorem coupled_force_difference_bound {a b d n J₀ J₁ A P g u v w out : ℝ≥0∞}
    (hn : n ≤ 1) (hb : a*b ≤ n) (hd : a^3*d ≤ n^2)
    (hu : u ≤ J₀*a^2*g) (hv : v ≤ J₁*a^2*u) (hw : w ≤ A*(b*u+d*v))
    (hOut : out ≤ P*b*w) :
    out ≤ P*A*J₀*(1+J₁)*n^2*g := by
  have hV : v ≤ J₁*a^2*(J₀*a^2*g) := hv.trans (mul_le_mul_right hu _)
  have hb₂ : (a*b)^2 ≤ n^2 := pow_le_pow_left' hb 2
  have hbD : (a*b)*(a^3*d) ≤ n^2 := calc
    _ ≤ n*(n^2) := mul_le_mul' hb hd
    _ ≤ 1*(n^2) := mul_le_mul_left hn _
    _ = _ := one_mul _
  calc
    _ ≤ (P*b)*(A*(b*u+d*v)) := hOut.trans (mul_le_mul_right hw _)
    _ ≤ (P*b)*(A*(b*(J₀*a^2*g)+d*(J₁*a^2*(J₀*a^2*g)))) :=
      mul_le_mul_right (mul_le_mul_right (add_le_add (mul_le_mul_right hu b)
        (mul_le_mul_right hV d)) A) _
    _ = P*A*J₀*((a*b)^2+J₁*((a*b)*(a^3*d)))*g := by ring
    _ ≤ P*A*J₀*(n^2+J₁*n^2)*g :=
      mul_le_mul_left (mul_le_mul_right (add_le_add hb₂ (mul_le_mul_right hbD _)) _) _
    _ = _ := by ring

theorem exists_fixedCoupledForce {T : ℝ} {ρ : SpaceTime → ℝ}
    (step : MassSlabL2 T ρ → MassSlabL2 T ρ)
    (hstep : ∀ F G : MassSlabL2 T ρ, ‖step F-step G‖ ≤ (1/2:ℝ)*‖F-G‖) :
    ∃ F : MassSlabL2 T ρ, step F = F ∧ ‖F‖ ≤ 2*‖step 0‖ ∧
      ∀ G : MassSlabL2 T ρ, step G = G → G = F := by
  have h : ContractingWith (1/2:ℝ≥0) step := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro F G
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hstep F G
  let F := h.fixedPoint step
  have hF : step F = F := h.fixedPoint_isFixedPt
  refine ⟨F,hF,?_,fun G hG => h.fixedPoint_unique hG⟩
  have hdist := h.dist_fixedPoint_le (0 : MassSlabL2 T ρ)
  rw [dist_zero_left,dist_zero_left] at hdist
  change ‖F‖ ≤ ‖step 0‖ / (1-(↑(1/2:ℝ≥0):ℝ)) at hdist
  norm_num [div_eq_mul_inv,mul_comm] at hdist ⊢
  exact hdist

end ChaplyginBlowup.Acoustic
