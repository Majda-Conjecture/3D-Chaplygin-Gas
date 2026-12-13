import ChaplyginBlowup.OuterSeedFirstRayNormalTimeBounds
import ChaplyginBlowup.OuterSeedActualFirstRaySpatialClass
import ChaplyginBlowup.SeedClosedVelocityTensorGrades

/-! The original seed velocity and the normal of its selected ray use
one order-sixteen spatial weight for their actual closed time grades. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- Common spatial tensor bounds for the seed velocity through time grade
`2` and the actual phase normal through time grade `1`. -/
def FirstOuterRayVelocityNormalTimeClass {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (budget : ℝ) : Prop :=
  let I := Icc (0:ℝ) (S/μ)
  let Ω := I ×ˢ (univ : Set Space)
  let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
  let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
  let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
  ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
    (∀ j ≤ 2, ∀ n (t : I) x,
      ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin Ω (d j) v (t,y)) x‖ ≤ H*weight n A r) ∧
    ∀ j ≤ 1, ∀ n (t : I) x,
      ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin Ω (d j) m (t,y)) x‖ ≤ H*weight n A r

theorem FirstOuterRayVelocityNormalTimeClass.mono_budget
    {μ S ℓ K a b : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    (h : FirstOuterRayVelocityNormalTimeClass ray a) (hab : a ≤ b) :
    FirstOuterRayVelocityNormalTimeClass ray b := by
  rcases h with ⟨H,r,A,hH,hr,hA,hLog,hV,hM⟩
  exact ⟨H,r,A,hH,hr,hA,hLog.trans hab,hV,hM⟩

set_option maxHeartbeats 14000000 in
/-- Combine the same parent's weighted state traces and its selected
inverse map with the closed transport equation for the phase normal. -/
theorem exists_first_ray_velocity_normal_time_class_of_state :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ S ℓ K R Bs Bx : ℝ} {f : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => f.v z.1 z.2)),
      let I := Icc (0:ℝ) (S/μ)
      WeightedSeedStateClass f (S/μ) (5/4) R Bs →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
        (I ×ˢ (univ : Set Space)) →
      FirstOuterRaySelectedSpatialClass (R := R) ray Bx →
      FirstOuterRayVelocityNormalTimeClass ray (C*(1+Bs+Bx)) := by
  rcases exists_first_ray_normal_time_tensor_bounds with ⟨C,hC,normal⟩
  let C₀ := Real.log 6+4*C+3
  let C₁ := 4*C+4
  have hlog₆ : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₀+C₁,by positivity,?_⟩
  intro μ S ℓ K R Bs Bx f ray I state smooth maps
  have vData := state.closed_velocity_time_tensor_bounds ray.time_pos (by norm_num) smooth
  rcases vData with ⟨Hv,rv,Av,hHv,hrv,hAv,hBv,hV⟩
  rcases maps with ⟨Hx,rx,Ax,hHx,hrx,hAx,hBx,_,hMaps⟩
  let H := Hv*Hx
  let r := rv*rx
  let A := Av+Ax
  let A₁ := A+(1+A)
  let A₂ := A₁+(1+A₁)
  let L := r*Real.exp (C*(1+A₁))
  let M := 6*(H*L)^2
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hHv hHx
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hrv hrx
  have hA : 0 ≤ A := add_nonneg hAv hAx
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hAA : A ≤ A₂ := by dsimp only [A₂,A₁]; linarith only [hA]
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hr (Real.one_le_exp (by positivity))
  have hHL : 1 ≤ H*L := one_le_mul_of_one_le_of_one_le hH hL
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hHL)
  have hHM : H ≤ M := calc
    _ ≤ H*L := le_mul_of_one_le_right (zero_le_one.trans hH) hL
    _ ≤ M := by dsimp only [M]; nlinarith only [hHL,mul_nonneg (sub_nonneg.mpr hHL) (zero_le_one.trans hHL)]
  have enlarge (n : ℕ) {Q ρ a : ℝ} (hQ : 0 ≤ Q) (hQH : Q ≤ H)
      (hρ : 0 ≤ ρ) (hρr : ρ ≤ r) (ha : a ≤ A) : Q*weight n a ρ ≤ H*weight n A r := by
    unfold weight
    gcongr
  have capV (j : ℕ) (hj : j ≤ 2) (n : ℕ) (t : I) (x : Space) :=
    (hV j hj n t x).trans (enlarge n (zero_le_one.trans hHv)
      (le_mul_of_one_le_right (zero_le_one.trans hHv) hHx) (zero_le_one.trans hrv)
      (le_mul_of_one_le_right (zero_le_one.trans hrv) hrx) (le_add_of_nonneg_right hAx))
  have capY (n : ℕ) (hn : 0 < n) (t : I) (x : Space) :=
    ((hMaps n hn t x).2).trans (enlarge n (zero_le_one.trans hHx)
      (le_mul_of_one_le_left (zero_le_one.trans hHx) hHv) (zero_le_one.trans hrx)
      (le_mul_of_one_le_left (zero_le_one.trans hrx) hrv) (le_add_of_nonneg_left hAv))
  have hN := normal ray hH hA hr capY (capV 0 (by decide))
  have hLogH : Real.log H = Real.log Hv+Real.log Hx :=
    Real.log_mul (zero_lt_one.trans_le hHv).ne' (zero_lt_one.trans_le hHx).ne'
  have hLogr : Real.log r = Real.log rv+Real.log rx :=
    Real.log_mul (zero_lt_one.trans_le hrv).ne' (zero_lt_one.trans_le hrx).ne'
  have hLogL : Real.log L = Real.log r+C*(1+A₁) := by
    dsimp only [L]
    rw [Real.log_mul (zero_lt_one.trans_le hr).ne' (Real.exp_pos _).ne',Real.log_exp]
  have hLogM : Real.log M = Real.log 6+2*(Real.log H+Real.log L) := by
    dsimp only [M]
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      Real.log_mul (zero_lt_one.trans_le hH).ne' (zero_lt_one.trans_le hL).ne']
    norm_num
  have hPaid : Real.log H+Real.log r+A ≤ Bs+Bx := by
    rw [hLogH,hLogr]
    dsimp only [A]
    linarith only [hBv,hBx]
  have hLog : Real.log M+Real.log r+A₂ ≤ (C₀+C₁)*(1+Bs+Bx) := by
    have hHlog := Real.log_nonneg hH
    have hrlog := Real.log_nonneg hr
    have hB : 0 ≤ Bs+Bx := (by positivity : 0 ≤ Real.log H+Real.log r+A).trans hPaid
    rw [hLogM,hLogL]
    dsimp only [A₂,A₁,C₀,C₁]
    nlinarith only [mul_le_mul_of_nonneg_left hPaid hC₁.le, hHlog,hrlog,
      mul_nonneg hC.le hHlog, mul_nonneg hC.le hrlog,
      mul_nonneg hC₀ hB, hC₁.le]
  refine ⟨M,r,A₂,hM,hr,hA₂,hLog,?_,hN⟩
  intro j hj n t x
  apply (capV j hj n t x).trans
  have hW : weight n A r ≤ weight n A₂ r := by
    unfold weight
    gcongr
  exact mul_le_mul hHM hW (by unfold weight; positivity) (zero_le_one.trans hM)

end ChaplyginBlowup.Seed
