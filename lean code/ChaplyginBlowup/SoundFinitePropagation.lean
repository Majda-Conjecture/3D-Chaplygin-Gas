import ChaplyginBlowup.ShrinkingBallEnergy
import ChaplyginBlowup.SoundDifferenceWork

/-! Finite propagation for the physical sound-speed formulation. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace ChaplyginBlowup.Gluing

open Acoustic

set_option maxHeartbeats 3800000 in
/-- Two smooth solutions agree at the tip if they agree on a sufficiently
large initial ball. The characteristic speed bound is for the reference. -/
theorem soundSolutions_eq_at_of_initial_ball {S T R speed K : ℝ}
    (hT : 0 < T) (hTS : T < S) (hspeed : 0 ≤ speed) (hR : speed*T < R) (hK : 0 ≤ K)
    (center : Space) {v w : ℝ → Space → Space} {c a : ℝ → Space → ℝ}
    (hV : ContDiffOn ℝ ∞ (Function.uncurry v) (Ico 0 S ×ˢ (univ : Set Space)))
    (hW : ContDiffOn ℝ ∞ (Function.uncurry w) (Ico 0 S ×ˢ (univ : Set Space)))
    (hC : ContDiffOn ℝ ∞ (Function.uncurry c) (Ico 0 S ×ˢ (univ : Set Space)))
    (hA : ContDiffOn ℝ ∞ (Function.uncurry a) (Ico 0 S ×ˢ (univ : Set Space)))
    (hv : SoundEquations v c S) (hw : SoundEquations w a S)
    (hVspeed : ∀ t ∈ Ioo 0 T, ∀ x : Space, ‖v t x‖ + |c t x| ≤ speed)
    (hDerivatives : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center R,
      |divergence (v t) x| ≤ K ∧ |divergence (w t) x| ≤ K ∧
        ‖fderiv ℝ (w t) x‖ ≤ K ∧ ‖fderiv ℝ (c t) x‖ ≤ K)
    (hInit : ∀ x ∈ Metric.ball center R, v 0 x = w 0 x ∧ c 0 x = a 0 x) :
    v T center = w T center ∧ c T center = a T center := by
  let P (z : SpaceTime) := c z.1 z.2 - a z.1 z.2
  let Q (z : SpaceTime) := v z.1 z.2 - w z.1 z.2
  let E (z : SpaceTime) := soundDifferenceEnergy (P z) (Q z)
  let F (z : SpaceTime) := soundDifferenceFlux (v z.1 z.2) (c z.1 z.2) (P z) (Q z)
  let B (z : SpaceTime) := soundDifferenceWork (v z.1) (w z.1) (c z.1)
    (fun x => P (z.1,x)) (fun x => Q (z.1,x)) z.2
  let I := Ico (0:ℝ) S ×ˢ (univ : Set Space)
  have hP : ContDiffOn ℝ ∞ P I := hC.sub hA
  have hQ : ContDiffOn ℝ ∞ Q I := hV.sub hW
  have hE : ContDiffOn ℝ ∞ E I := ((hP.pow 2).add (hQ.norm_sq ℝ)).div_const 2
  have hF : ContDiffOn ℝ ∞ F I := (hE.smul hV).sub ((hC.mul hP).smul hQ)
  have hTime : Icc 0 T ⊆ Ico 0 S := fun _ ha => ⟨ha.1,ha.2.trans_lt hTS⟩
  have hTime' : Ioo 0 T ⊆ Ico 0 S := Ioo_subset_Icc_self.trans hTime
  have hE₀ : ContinuousOn E (Icc 0 T ×ˢ (univ : Set Space)) :=
    hE.continuousOn.mono (prod_mono hTime Subset.rfl)
  have hE₁ : ContDiffOn ℝ 1 E (Ioo 0 T ×ˢ (univ : Set Space)) :=
    (hE.of_le (by simp)).mono (prod_mono hTime' Subset.rfl)
  have hF₁ : ContDiffOn ℝ 1 F (Ioo 0 T ×ˢ (univ : Set Space)) :=
    (hF.of_le (by simp)).mono (prod_mono hTime' Subset.rfl)
  have hBalance (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      timePartial E (t,x) = B (t,x) - divergence (fun y => F (t,y)) x := by
    let O := Ioo (0:ℝ) S ×ˢ (univ : Set Space)
    have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
    have hNear : O ∈ 𝓝 (t,x) := hO.mem_nhds ⟨⟨ht.1,ht.2.trans hTS⟩,trivial⟩
    have hSub : O ⊆ I := prod_mono Ioo_subset_Ico_self Subset.rfl
    have hvt := ((hV.mono hSub).contDiffAt hNear).differentiableAt (by simp)
    have hwt := ((hW.mono hSub).contDiffAt hNear).differentiableAt (by simp)
    have hct := ((hC.mono hSub).contDiffAt hNear).differentiableAt (by simp)
    have hat := ((hA.mono hSub).contDiffAt hNear).differentiableAt (by simp)
    have hSl := hasFDerivAt_prodMk_right (𝕜 := ℝ) t x
    have h := soundDifferenceEnergy_balance hv hw (hTime' ht)
      (slice_derivative hct).differentiableAt.differentiableWithinAt
      (slice_derivative hat).differentiableAt.differentiableWithinAt
      (slice_derivative hvt).differentiableAt.differentiableWithinAt
      (slice_derivative hwt).differentiableAt.differentiableWithinAt
      (hct.hasFDerivAt.comp x hSl).differentiableAt
      (hat.hasFDerivAt.comp x hSl).differentiableAt
      (hvt.hasFDerivAt.comp x hSl).differentiableAt
      (hwt.hasFDerivAt.comp x hSl).differentiableAt
    have hD := slice_derivative (((hE.mono hSub).contDiffAt hNear).differentiableAt (by simp))
    exact hD.unique (h.hasDerivAt (Ici_mem_nhds ht.1))
  have hFlux (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : ‖F (t,x)‖ ≤ speed * E (t,x) :=
    (norm_soundDifferenceFlux_le (v t x) (c t x) (P (t,x)) (Q (t,x))).trans
      (mul_le_mul_of_nonneg_right (hVspeed t ht x) (soundDifferenceEnergy_nonneg ..))
  have hWork (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) (hx : x ∈ Metric.closedBall center R) :
      B (t,x) ≤ (6*K) * E (t,x) := by
    obtain ⟨hv',hw',hW',hC'⟩ := hDerivatives t ht x hx
    exact soundDifferenceWork_le hK hv' hw' hW' hC'
  have hStart (x : Space) (hx : x ∈ Metric.ball center R) : E (0,x) = 0 := by
    obtain ⟨h₀,h₁⟩ := hInit x hx
    simp [E,P,Q,soundDifferenceEnergy,h₀,h₁]
  have hz := energy_zero_at_cone_tip hT hspeed hR center hE₀ hE₁ hF₁
    (fun t ht x => soundDifferenceEnergy_nonneg (P (t,x)) (Q (t,x))) hFlux hWork hBalance hStart
  have hr := soundDifferenceEnergy_eq_zero hz
  exact ⟨sub_eq_zero.mp hr.2,sub_eq_zero.mp hr.1⟩

end ChaplyginBlowup.Gluing
