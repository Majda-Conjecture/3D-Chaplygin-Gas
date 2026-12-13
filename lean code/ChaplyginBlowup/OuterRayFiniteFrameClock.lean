import ChaplyginBlowup.OuterRayRenewalAtPhysicalTarget
import ChaplyginBlowup.OuterExactLayerHistory

/-! At the target of a new packet, the actual old-layer velocity gradient and
the actual two central directions give the coefficients of the following
clock. Only the already constructed coupling prefix is used. -/
noncomputable section
open Set
open EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

private theorem frameScale_monotone {z : ℝ} (hz : 2 ≤ z) : Monotone (outerFrameScale z) := by
  have hfast (i : ℕ) : 1 ≤ outerFastScale z i := by
    induction i with
    | zero => exact one_le_two.trans hz
    | succ i hi => exact one_le_pow₀ hi
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    apply pow_le_pow_left₀ (zero_le_one.trans (hfast i))
    exact (le_mul_of_one_le_right (zero_le_one.trans (hfast i)) (hfast i)).trans_eq (pow_two _).symm

private theorem shearSize_pos {z : ℝ} (hz : 2 ≤ z) (i : ℕ) : 0 < outerShearSize z i := by
  cases i with
  | zero => exact pow_pos (pow_pos (zero_lt_two.trans_le hz) _) _
  | succ i => exact Real.exp_pos _

theorem exact_outer_clock_from_central_ray {Label : Type*} {D : PhysicalGeometryData Label}
    {F F₁ Z Z₁ : ℝ → ℝ} (geom : PhysicalGeometryConclusion D F F₁ Z Z₁)
    {μ z : ℝ} (hμ : 0 < μ) (hz : 2 ≤ z) (hx : 12000 ≤ outerFrameScale z 0)
    {n : ℕ} (old : ExactOuterLayer μ z n)
    (aOld : D.a = old.coupling) (sigma : D.σ = Real.sqrt old.tilt)
    (scale : D.y = (outerFrameScale z (n+1))⁻¹)
    (budget : 1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1)
    (center : D.M D.center D.targetTime = μ⁻¹ • fderiv ℝ (old.flow.v (D.targetTime/μ)) 0)
    (past : Fin (n+1) → ℝ) (first : past 0 = 1)
    (last : past (Fin.last n) = old.coupling)
    (steps : ∀ i : Fin n, |past i.succ / past i.castSucc-1| ≤ 22*(outerFrameScale z i ^ 4)⁻¹) :
    let t := D.targetTime/μ
    let M := μ⁻¹ • fderiv ℝ (old.flow.v t) 0
    let p := unit (D.r D.center D.targetTime)
    let q := unit (D.w D.center D.targetTime)
    let a := frameMatrix M p q 0 1
    let β := frameMatrix M p q 2 1 / a
    let tNext := t+(outerFrameScale z (n+2)/Real.sqrt (β*a*outerShearSize z (n+1)))/μ
    a = D.nextCoupling ∧ β = D.nextTilt ∧
      |a/old.coupling-1| ≤ 22*(outerFrameScale z n ^ 4)⁻¹ ∧
      a ∈ Icc (1/2) 2 ∧ |Real.log a| ≤ 132*(outerFrameScale z 0 ^ 4)⁻¹ ∧
      β*(outerFrameScale z (n+1))^2 ∈ Icc (1/2) 2 ∧
      t < tNext ∧ outerSlowWidth z (n+1)/(2*μ) ≤ tNext-t ∧
        tNext-t ≤ 2*outerSlowWidth z (n+1)/μ := by
  intro t M p q a β tNext
  have mono := frameScale_monotone hz
  have hxN := hx.trans (mono (Nat.zero_le n))
  have hxT := mono (Nat.le_succ n)
  have hy : D.y⁻¹ = outerFrameScale z (n+1) := by rw [scale,inv_inv]
  have hfirstTilt := old.tiltRange
  change old.tilt*(outerFrameScale z n)^2 ∈ Icc (1/2) 2 at hfirstTilt
  have htilt : 0 < old.tilt := pos_of_mul_pos_left
    ((by norm_num : (0:ℝ) < 1/2).trans_le hfirstTilt.1) (sq_nonneg _)
  have transfer := Ray.PhysicalGeometryConclusion.frame_renewal_at_physical_target geom hxN
    (hxT.trans_eq hy.symm) (by rw [sigma,Real.sq_sqrt htilt.le]; exact hfirstTilt.2) budget
  change frameMatrix (D.M D.center D.targetTime) p q 0 1 = _ ∧
    frameMatrix (D.M D.center D.targetTime) p q 2 1 / _ = _ ∧ _ at transfer
  rw [center,aOld,hy] at transfer
  obtain ⟨ha,hβ,relative,tilt⟩ := transfer
  change |a/old.coupling-1| ≤ _ at relative
  change β*(outerFrameScale z (n+1))^2 ∈ Icc (1/2) 2 at tilt
  let seq (j : ℕ) := if h : j ≤ n then past ⟨j,Nat.lt_succ_of_le h⟩ else a
  have oldVal (j : Fin (n+1)) : seq j = past j := by simp only [seq,dif_pos (Nat.le_of_lt_succ j.isLt)]
  have newVal : seq (n+1) = a := dif_neg (Nat.not_succ_le_self _)
  have start : seq 0 = 1 := (oldVal 0).trans first
  have hist (j : ℕ) (hj : j < n+1) :
      |seq (j+1)/seq j-1| ≤ 22*(outerFrameScale z j ^ 4)⁻¹ := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | heq
    · let i : Fin n := ⟨j,h⟩
      exact (oldVal i.succ).symm ▸ (oldVal i.castSucc).symm ▸ steps i
    · subst j
      rw [newVal,show seq n = old.coupling from (oldVal (Fin.last n)).trans last]
      exact relative
  obtain ⟨lower,upper,logBound⟩ := outer_frameCoupling_bounds hz hx seq start hist (n+1) le_rfl
  rw [newVal] at lower upper logBound
  have hX : 0 < outerFrameScale z (n+1) :=
    (by norm_num : (0:ℝ) < 12000).trans_le (hxN.trans hxT)
  have hY := hX.trans_le (mono (Nat.le_succ (n+1)))
  have width := outer_target_delay_bounds hX hY (shearSize_pos hz (n+1)) ⟨lower,upper⟩ tilt
  rw [← outerSlowWidth_eq (one_le_two.trans hz) (n+1)] at width
  have delta : tNext-t =
      (outerFrameScale z (n+2)/Real.sqrt (β*a*outerShearSize z (n+1)))/μ := by
    dsimp only [tNext]
    ring
  have lo : outerSlowWidth z (n+1)/(2*μ) ≤ tNext-t := by
    rw [delta,← div_div]
    exact div_le_div_of_nonneg_right width.1 hμ.le
  exact ⟨ha,hβ,relative,⟨lower,upper⟩,logBound,tilt,
    sub_pos.mp ((div_pos (outerSlowWidth_pos (one_le_two.trans hz) _) (mul_pos zero_lt_two hμ)).trans_le lo),
    lo,delta.trans_le (div_le_div_of_nonneg_right width.2 hμ.le)⟩

end ChaplyginBlowup.Acoustic
