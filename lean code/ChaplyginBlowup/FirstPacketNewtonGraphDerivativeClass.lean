import ChaplyginBlowup.OuterSeedFirstRayFiniteProfileCoefficients
import ChaplyginBlowup.FirstPacketClosedPhaseTimeCoefficient
import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.SoundProfilePhaseCoefficientMixedWeight

/-! The original parent and its actual ray supply all derivative arrays
needed by the Newton graph constructor. The common logarithmic cost is
chosen before the parent, Mach number, and measured profile radius. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 8000000 in
theorem exists_first_ray_newton_graph_derivative_class :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {μ S ℓ K Rseed R B Tparent : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
      1 ≤ K → 1 ≤ Rseed → Rseed ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      WeightedSeedStateClass u (S/μ) (5/4) Rseed B →
      let T := S/μ
      let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let old (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let normal (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
      let ψ (z : SpaceTime) := -⟪normal z,u.v z.1 z.2⟫_ℝ
      ContDiffOn ℝ ∞ old slab →
      ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
        Real.log H+Real.log r+A ≤ C*(1+Real.log (1+T)+Real.log K+B) ∧
        (∀ (t : Icc (0:ℝ) T) j, j ≤ 2 → ∀ m x,
          ‖profileSlabTimeWordJet transverseLabelAngleAxis 1
            (profileSoundFibre (old ∘ Prod.fst)) j t m x‖ ≤ H*weight (m+j) A r) ∧
        (∀ (t : Icc (0:ℝ) T) j, j ≤ 2 → ∀ m x,
          ‖orderedWordJet transverseLabelAngleAxis
            (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ H*weight (m+j) A r) ∧
        ProfileTotalJetBound T normal 2 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T ψ 2 0 A r (fun _ => H) ∧
        ClosedProfileCylinderBounds T (5/4) R A r 3 (fun _ => 1)
          ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) (fun _ => H) := by
  obtain ⟨Cn,hCn,coefficients⟩ := exists_first_ray_finite_profile_coefficient_class 2
  obtain ⟨Cp,hCp,measured⟩ := exists_exactParent_cylinderWords_to_order 3
  refine ⟨4*Cn+Cp+16,by linarith only [hCn,hCp],?_⟩
  intro μ S ℓ K Rseed R B Tparent u ray hK hRseed hRadius hWindow sol state T slab old Y normal ψ hOld
  obtain ⟨Hn,rn,An,L,hHn,hrn,hAn,hL,costN,hV,_,_,hNormal,_⟩ :=
    coefficients ray hK hRseed hWindow sol state hOld
  obtain ⟨Hp,rp,Ap,hHp,hrp,hAp,costP,words⟩ :=
    measured ray.time_pos hWindow (by norm_num) (zero_lt_one.trans_le hRseed) hRadius sol state hOld
  let D := 4*Hn*L^2
  let H := 9*D^2*(Hp+1)
  let r := 2*rn*rp
  let A := An+Ap
  have hD : 1 ≤ D ∧ Hn ≤ D := by
    have hLsq : 1 ≤ L^2 := one_le_pow₀ hL
    dsimp only [D]
    constructor <;> nlinarith only [hHn,hLsq]
  have hCaps : 1 ≤ H ∧ D ≤ H ∧ 9*D^2 ≤ H ∧ Hp+1 ≤ H := by
    have hDsq : 1 ≤ D^2 := one_le_pow₀ hD.1
    have hNine : 1 ≤ 9*D^2 := by linarith only [hDsq]
    have hHp₁ : 1 ≤ Hp+1 := by linarith only [hHp]
    have hDH : 9*D^2 ≤ H := le_mul_of_one_le_right (by positivity) hHp₁
    refine ⟨one_le_mul_of_one_le_of_one_le hNine hHp₁,?_,hDH,
      le_mul_of_one_le_left (by linarith only [hHp]) hNine⟩
    exact (show D ≤ 9*D^2 from by nlinarith only [hD.1]).trans hDH
  have parameters : 1 ≤ r ∧ 2*rn ≤ r ∧ rp ≤ r ∧ An ≤ A ∧ Ap ≤ A ∧ 0 ≤ A := by
    have hrn₂ : 1 ≤ 2*rn := by linarith only [hrn]
    exact ⟨one_le_mul_of_one_le_of_one_le hrn₂ hrp,
      le_mul_of_one_le_right (by positivity) hrp,
      le_mul_of_one_le_left (zero_le_one.trans hrp) hrn₂,
      le_add_of_nonneg_right hAp,le_add_of_nonneg_left hAn,add_nonneg hAn hAp⟩
  rcases parameters with ⟨hr,h2rn,hrpR,hAnA,hApA,hA⟩
  have timeCap (j : ℕ) (hj : j ≤ 2) : Hn*profileTimeFactor L j ≤ D := by
    have ht : profileTimeFactor L j ≤ profileTimeFactor L 2 := by
      unfold profileTimeFactor
      exact mul_le_mul (pow_le_pow_right₀ hL hj)
        (pow_le_pow_left₀ (by positivity) (show (j.factorial:ℝ) ≤ ((2:ℕ).factorial:ℝ) from
          Nat.cast_le.mpr (Nat.factorial_le hj)) 2) (by positivity)
        (pow_nonneg (zero_le_one.trans hL) _)
    calc
      _ ≤ Hn*profileTimeFactor L 2 := mul_le_mul_of_nonneg_left ht (zero_le_one.trans hHn)
      _ = D := by norm_num [profileTimeFactor,D]; ring
  have hnD : ProfileTotalJetBound T normal 2 0 An rn (fun _ => D) :=
    (hNormal.mono_weight le_rfl (zero_le_one.trans hrn) le_rfl (by decide)
      (fun j _ => mul_nonneg (zero_le_one.trans hHn) (profileTimeFactor_nonneg (zero_le_one.trans hL) j))).mono_budget
        (zero_le_one.trans hrn) timeCap
  have hψD : ProfileTotalJetBound T ψ 2 0 An rn (fun _ => 9*D^2) :=
    ray.closed_phase_time_total_jets n₀ hAn (zero_le_one.trans hrn) (zero_le_one.trans hD.1) hnD
      (hV.mono_budget (zero_le_one.trans hrn) (fun _ _ => hD.2))
  refine ⟨H,r,A,hCaps.1,hr,hA,?_,?_,?_,?_,?_,?_⟩
  case refine_1 =>
    have hB : 0 ≤ B := by
      obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hBudget,_⟩ := state
      exact (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hBudget
    let Λ := 1+Real.log (1+T)+Real.log K+B
    have hLogT : 0 ≤ Real.log (1+T) := Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le)
    have hLogK := Real.log_nonneg hK
    have hΛ : 1 ≤ Λ := by dsimp only [Λ]; linarith only [hLogT,hLogK,hB]
    have costP' : Real.log Hp+Real.log rp+Ap ≤ Cp*Λ := costP.trans
      (mul_le_mul_of_nonneg_left (by dsimp only [Λ]; linarith only [hLogT,hLogK]) hCp.le)
    have hHpLog : Real.log (Hp+1) ≤ Real.log 2+Real.log Hp := by
      rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : Hp ≠ 0)]
      exact Real.log_le_log (by positivity) (by linarith only [hHp])
    have hLogD : Real.log D = Real.log 4+Real.log Hn+2*Real.log L := by
      dsimp only [D]
      rw [Real.log_mul (by positivity : 4*Hn ≠ 0) (by positivity : L^2 ≠ 0),
        Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity : Hn ≠ 0),Real.log_pow]
      norm_num
    dsimp only [H,r,A]
    rw [Real.log_mul (by positivity : 9*D^2 ≠ 0) (by positivity : Hp+1 ≠ 0),
      Real.log_mul (by norm_num : (9:ℝ) ≠ 0) (by positivity : D^2 ≠ 0),Real.log_pow,hLogD,
      Real.log_mul (by positivity : 2*rn ≠ 0) (by positivity : rp ≠ 0),
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : rn ≠ 0)]
    have h9 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    change _ ≤ (4*Cn+Cp+16)*Λ
    change Real.log Hn+Real.log rn+An+Real.log L ≤ Cn*Λ at costN
    norm_num only [Nat.cast_ofNat]
    nlinarith only [costN,costP',hHpLog,h9,h4,h2,hΛ,Real.log_nonneg hHn,Real.log_nonneg hrn,hAn]
  case refine_2 =>
    intro t j hj m x
    have hb : ‖profileSlabTimeWordJet transverseLabelAngleAxis 1
        (profileSoundFibre (old ∘ Prod.fst)) j t m x‖ ≤ (Hp+1)*weight (m+j) Ap rp := by
      simpa only [profileSlabTimeWordJet,one_smul] using
        words.full_state_pointwise ray.time_pos hrp hOld t j (by omega) m x
    exact hb.trans (mul_le_mul hCaps.2.2.2
      (weight_le_of_parameters hApA (zero_le_one.trans hrp) hrpR (m+j))
      (by unfold weight; positivity) (zero_le_one.trans hCaps.1))
  case refine_3 =>
    intro t j hj m x
    have hb : ‖orderedWordJet transverseLabelAngleAxis
        (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ D*weight (m+j) An (2*rn) := by
      change ‖orderedWordJet transverseLabelAngleAxis
        (fun y : Space × ℝ => iteratedDerivWithin j (fun s => normal (s,y.1)) (Icc 0 T) t) x m‖ ≤ _
      simpa only [Nat.add_zero] using hnD.labelAngleLift ray.time_pos (zero_le_one.trans hrn)
        (fun _ => zero_le_one.trans hD.1) (ray.closed_material_phase n₀).2.1 t j hj x m
    exact hb.trans (mul_le_mul hCaps.2.1
      (weight_le_of_parameters hAnA (by positivity) h2rn (m+j))
      (by unfold weight; positivity) (zero_le_one.trans hCaps.1))
  case refine_4 =>
    exact (hnD.mono_weight hAnA (zero_le_one.trans hrn)
      ((show rn ≤ 2*rn from by linarith only [hrn]).trans h2rn) le_rfl
      (fun _ _ => zero_le_one.trans hD.1)).mono_budget (zero_le_one.trans hr) (fun _ _ => hCaps.2.1)
  case refine_5 =>
    exact (hψD.mono_weight hAnA (zero_le_one.trans hrn)
      ((show rn ≤ 2*rn from by linarith only [hrn]).trans h2rn) le_rfl
      (fun _ _ => by positivity)).mono_budget (zero_le_one.trans hr) (fun _ _ => hCaps.2.2.1)
  case refine_6 =>
    intro t j hj m
    have hw := words t j hj m
    have hPay : Hp*weight (m+j) Ap rp ≤ H*weight (m+j) A r :=
      mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans hCaps.2.2.2)
        (weight_le_of_parameters hApA (zero_le_one.trans hrp) hrpR (m+j))
        (by unfold weight; positivity) (zero_le_one.trans hCaps.1)
    simpa only [inv_one] using
      And.intro hw.1.1 (And.intro (hw.1.2.trans hPay) (And.intro hw.2.1 (hw.2.2.trans hPay)))

end ChaplyginBlowup.Seed
