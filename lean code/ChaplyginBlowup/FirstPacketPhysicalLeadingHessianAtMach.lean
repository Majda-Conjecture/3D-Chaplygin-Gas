import ChaplyginBlowup.FirstPacketPhysicalLeadingHessian
import ChaplyginBlowup.FirstPacketParentInverseBudget
import ChaplyginBlowup.OuterSeedFirstRaySchedule
import ChaplyginBlowup.SeedFirstSignedCurvatureAtScale

/-! The signed leading matrix on the selected parent fits the first
window. Its slow gradient is measured on that same parent's inverse
budget before estimating the two geometric gains. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- The actual first-packet bound on the early ray size is uniform over the allowed horizon widths. -/
theorem eventually_first_packet_ray_early_factor_le_one :
    ∀ᶠ X : ℝ in atTop, ∀ Θ : ℝ, 0 ≤ Θ → Θ ≤ 4*X^2 →
      8232*Real.exp 9*Θ^5*Real.exp (-(1/(4*Real.sqrt ((X^2)⁻¹)))) ≤ 1 := by
  let C := 8232*Real.exp 9*(4:ℝ)^5
  have vanish : Tendsto (fun X : ℝ => C*(X^(10:ℕ)*Real.exp (-(1/4:ℝ)*X))) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Real.rpow_ofNat,mul_zero] using
      (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 1)
        (by norm_num : (0:ℝ) < 1/4) (10:ℝ)).const_mul C
  filter_upwards [eventually_ge_atTop (1:ℝ),vanish.eventually (Iio_mem_nhds zero_lt_one)] with X hX paid
  intro Θ hΘ cap
  have hXp := zero_lt_one.trans_le hX
  have decay : -(1/(4*Real.sqrt ((X^2)⁻¹))) = -(1/4:ℝ)*X := by
    rw [← inv_pow,Real.sqrt_sq (inv_nonneg.mpr hXp.le)]
    field_simp [hXp.ne']
  rw [decay]
  calc
    _ ≤ 8232*Real.exp 9*(4*X^2)^5*Real.exp (-(1/4:ℝ)*X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΘ cap 5) (by positivity))
        (Real.exp_nonneg _)
    _ = C*(X^(10:ℕ)*Real.exp (-(1/4:ℝ)*X)) := by dsimp only [C]; ring
    _ ≤ 1 := le_of_lt paid

set_option maxHeartbeats 10000000 in
theorem eventually_first_packet_physical_leading_hessian_at_mach
    {Rm L Dparent η : ℝ} (hRm : 0 < Rm) (hL : 1 ≤ L) (hD : 0 ≤ Dparent) (hη : 0 < η) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let ℓ := Real.exp (-8*z)
      let G := 1+(1+Rm)*Real.log (X^L)
      let Pparent := Real.exp (Dparent*G)
      let B := μ⁻¹*Pparent
      let A := 64*Real.exp 6
      ∀ {K Cw Cf Cinv C₁ : ℝ} {bLin : ℕ} {f : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry f.v)),
        ray.data.Θ ≤ 4*X^2 → ray.data.σ = Real.sqrt ((X^2)⁻¹) →
        ray.data.hchild = outerShearSize z 1 →
        FirstOuterSeedParentInverseBudget bLin f T G Cw Cf Cinv C₁ Pparent →
        let d := 8232*Real.exp 9*ray.data.Θ^5*Real.exp (-(1/(4*ray.data.σ)))
        let lead := 2*μ^2*Real.exp z*B*(ℓ*A+d)
        0 ≤ lead ∧ lead*T^2/Real.pi^2 ≤ η/2 ∧
        ∀ {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
          FirstOuterPacketLeadingProfilesOn ray (fun w => (f.ρ w.1 w.2)⁻¹) N a V →
          let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
          let m (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
          ∀ (t : Icc (0:ℝ) T) (x : Space) (β : ℝ),
            let s := deriv (Angle.profile ℓ) β
            let J := velocityJacobian (Function.uncurry f.v) (t,x)
            let H := leadingPacketEnthalpyHessian (m (t,x)) 1 (⟪m (t,x),J (a (t,x))⟫_ℝ*s)
            |s| * ‖a (t,x)‖*‖m (t,x)‖ ≤ (A+1)*μ*Real.exp z ∧
              ‖H‖ ≤ 2*‖J‖*((A+1)*μ*Real.exp z) ∧
              ∀ q : Space, ⟪H q,q⟫_ℝ ≤ lead*‖q‖^2 := by
  let M := Rm*L
  let slope := (1+Rm)*L
  let C := M+Dparent*(1+slope)
  have hM : 0 < M := mul_pos hRm (zero_lt_one.trans_le hL)
  have hs : 0 ≤ slope := mul_nonneg (by linarith only [hRm]) (zero_le_one.trans hL)
  have hC : 0 ≤ C := add_nonneg hM.le (mul_nonneg hD (by linarith only [hs]))
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hM)
  filter_upwards [grow.eventually (eventually_first_signed_curvature_pays_window C η hC hη),
    grow.eventually eventually_first_packet_ray_early_factor_le_one,
    eventually_first_seed_ray_schedule_at_mach hM 0 1 1 le_rfl 0,
    Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with μ signed early schedule hμI
  intro X z S T ℓ G Pparent B A K Cw Cf Cinv C₁ bLin f ray hTheta hσ hChild inverse d lead
  have hμ : 0 < μ := hμI.1
  rcases schedule with ⟨hX,_,_,_,_,_,_,_,_,_,_,short,_⟩
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 16).trans hX
  have xp := zero_lt_one.trans_le hx
  have g : G = 1+slope*Real.log X := by dsimp only [G,slope]; rw [Real.log_rpow xp]; ring
  have hG : 1 ≤ G := by rw [g]; exact le_add_of_nonneg_right (mul_nonneg hs (Real.log_nonneg hx))
  have hP : 1 ≤ Pparent := Real.one_le_exp (mul_nonneg hD (zero_le_one.trans hG))
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hμ).mpr hμI.2) hP
  have muLog : M*Real.log X = -Real.log μ := by
    change M*Real.log (μ^(-1/M)) = _
    rw [Real.log_rpow hμ]
    field_simp [hM.ne']
  have logB : Real.log B ≤ C*(1+Real.log X) := by
    dsimp only [B,Pparent]
    rw [Real.log_mul (inv_ne_zero hμ.ne') (Real.exp_pos _).ne',Real.log_inv,Real.log_exp,← muLog,g]
    have hc₁ : Dparent ≤ C := by dsimp only [C]; nlinarith only [hM.le,mul_nonneg hD hs]
    have hc₂ : M+Dparent*slope ≤ C := by dsimp only [C]; linarith only [hD]
    calc
      _ = Dparent+(M+Dparent*slope)*Real.log X := by ring
      _ ≤ C+C*Real.log X := add_le_add hc₁ (mul_le_mul_of_nonneg_right hc₂ (Real.log_nonneg hx))
      _ = _ := by ring
  have clock : μ*T ≤ 1 := (show μ*T = S by dsimp only [T]; field_simp).le.trans short
  have hd : 0 ≤ d := by dsimp only [d]; positivity [ray.data.Theta_pos]
  have gate : d ≤ 1 := by simpa only [d,hσ] using early ray.data.Θ ray.data.Theta_pos.le hTheta
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have factor : 0 ≤ ℓ*A+d := add_nonneg (mul_nonneg (Real.exp_pos _).le hA) hd
  have leadPos : 0 ≤ lead := by dsimp only [lead]; positivity [zero_le_one.trans hB]
  have leadTime : lead*T^2/Real.pi^2 ≤ η/2 := by
    simpa only [lead,d,hσ,A,ℓ,z] using
      signed hμ.le ray.time_pos.le clock hB logB ray.data.Theta_pos.le hTheta
  refine ⟨leadPos,leadTime,?_⟩
  intro N a V profiles Y m t x β s J H
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hz])
  have actual := profiles.physical_leading_enthalpy_hessian_bounds hμ (Real.exp_pos _) hℓ₁ gate t x β
  have height : ray.data.hchild = Real.exp z := hChild
  obtain ⟨_hT,_Bg,_weak,_rep,_cPath,_vPath,inputs⟩ := inverse
  obtain ⟨_H,_r,_A,_hH,_hr,_hA,_cost,_order,_hP,_clock,_t,_tπ,_c,_cm,_density,_ae,
    _kv,_twiceKv,_flow,grad,_high⟩ := inputs (Function.uncurry f.v) (fun _ _ => rfl)
  have leadingCap : 2*μ*ray.data.hchild*‖J‖*(ℓ*A+d) ≤ lead := by
    rw [height]
    calc
      _ ≤ 2*μ*Real.exp z*Pparent*(ℓ*A+d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (grad t x) (by positivity)) factor
      _ = lead := by dsimp only [lead,B]; field_simp [hμ.ne']
  exact ⟨by simpa only [height] using actual.1,by simpa only [height] using actual.2.1,
    fun q => (actual.2.2 q).trans (mul_le_mul_of_nonneg_right leadingCap (sq_nonneg _))⟩

end ChaplyginBlowup.Seed
