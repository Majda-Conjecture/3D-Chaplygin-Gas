import ChaplyginBlowup.PacketCurvatureBound
import ChaplyginBlowup.InitialPacket
import ChaplyginBlowup.AngleEstimate

/-! The signed upper bound on the packet Hessian costs no positive power of
the frame. Its absolute operator norm retains the original shear X^1000. -/
noncomputable section
open ContinuousLinearMap InnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic EulerPacketNormalizedPrimary

theorem packet_enthalpy_hessian_norm_at_seed_scale {X μ C strength : ℝ}
    (hX : 1 ≤ X) (hC : 0 ≤ C) (pos : 0 ≤ strength)
    (cap : strength ≤ C*μ^2*(X^10)⁻¹) (m : Space) (θ : ℝ) :
    ‖leadingPacketEnthalpyHessian m strength (deriv (Angle.profile (angularWidth X)) θ)‖
      ≤ 2*C*μ^2*X^1000 := by
  have xp := zero_lt_one.trans_le hX
  have hν : 0 < angularWidth X := inv_pos.mpr (pow_pos xp _)
  have hν₁ : angularWidth X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hX)
  have big : 1 ≤ (angularWidth X)⁻¹ := (one_le_inv₀ hν).mpr hν₁
  have slope : |deriv (Angle.profile (angularWidth X)) θ| ≤ X^1010 := by
    rw [Angle.deriv_profile hν hν₁]
    have bounds := Angle.slope_bounds hν hν₁ θ
    rw [show X^1010 = (angularWidth X)⁻¹ from (inv_inv _).symm]
    exact abs_le.mpr ⟨(neg_le_neg big).trans bounds.1,bounds.2⟩
  have unitCap : ‖unit m‖ ≤ 1 := by
    by_cases null : m = 0
    · simp [null,unit]
    · exact (unit_norm null).le
  have rankCap : ‖rankOne ℝ (unit m) (unit m)‖ ≤ 1 := by
    rw [norm_rankOne]
    exact (mul_le_mul unitCap unitCap (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let p := deriv (Angle.profile (angularWidth X)) θ
  calc
    _ = |(-2)*strength*p| * ‖rankOne ℝ (unit m) (unit m)‖ := by
      rw [leadingPacketEnthalpyHessian,norm_smul,Real.norm_eq_abs]
    _ ≤ |(-2)*strength*p| := mul_le_of_le_one_right (abs_nonneg _) rankCap
    _ = 2*strength*|p| := by
      rw [abs_mul, abs_mul, abs_of_nonneg pos]
      norm_num
    _ ≤ (2*(C*μ^2*(X^10)⁻¹))*X^1010 :=
      mul_le_mul (mul_le_mul_of_nonneg_left cap (by norm_num)) slope (abs_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hC (sq_nonneg μ))
          (inv_nonneg.mpr (pow_nonneg xp.le 10))))
    _ = 2*C*μ^2*X^1000 := by
      rw [show X^1010 = X^10*X^1000 from pow_add X 10 1000]
      field_simp [xp.ne']

/-- Add the parent, the signed packet and the two actual operator errors.
The constants stay independent of the frame and Mach number. -/
theorem corrected_enthalpy_hessian_norm_at_seed_scale
    {X μ Cp Cs E err : ℝ} (hX : 1 ≤ X) (c₀ : 0 ≤ Cp) (e₀ : 0 ≤ E) (paid : err ≤ μ^2)
    (base packet approx exactH : Space →L[ℝ] Space)
    (hbase : ‖base‖ ≤ Cp*μ^2) (hpacket : ‖packet‖ ≤ 2*Cs*μ^2*X^1000)
    (happrox : ‖approx-base-packet‖ ≤ μ^2*(X^10)⁻¹)
    (hexact : ‖exactH-approx‖ ≤ E*err) : ‖exactH‖ ≤ (Cp+2*Cs+1+E)*μ^2*X^1000 := by
  have one : 1 ≤ X^1000 := one_le_pow₀ hX
  have enlarge (a : ℝ) (pa : 0 ≤ a) : a ≤ a*X^1000 := le_mul_of_one_le_right pa one
  have h1 := hbase.trans (enlarge _ (mul_nonneg c₀ (sq_nonneg _)))
  have h2 := happrox.trans ((mul_le_of_le_one_right (sq_nonneg μ)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hX))).trans (enlarge _ (sq_nonneg μ)))
  have h3 := hexact.trans ((mul_le_mul_of_nonneg_left paid e₀).trans (enlarge _ (mul_nonneg e₀ (sq_nonneg _))))
  have eq : exactH = (exactH-approx)+(approx-base-packet)+packet+base := by abel
  calc
    ‖exactH‖ = ‖(exactH-approx)+(approx-base-packet)+packet+base‖ := congrArg norm eq
    _ ≤ ‖exactH-approx‖+‖approx-base-packet‖+‖packet‖+‖base‖ := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ E*μ^2*X^1000+μ^2*X^1000+2*Cs*μ^2*X^1000+Cp*μ^2*X^1000 :=
      add_le_add (add_le_add (add_le_add h3 h2) hpacket) h1
    _ = _ := by ring

end ChaplyginBlowup.Seed
