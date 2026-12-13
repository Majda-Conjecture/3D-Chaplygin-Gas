import ChaplyginBlowup.AcousticJacobiBesselValue
import ChaplyginBlowup.AcousticSobolevWeakProduct

/-! Only the physical closed slab is used for coefficient bounds.
Constant continuation in time supplies globally defined spatial families.
Time derivatives on the open slab are the original ones. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

def clampTime {T : ℝ} (hT : 0 ≤ T) (z : SpaceTime) : SpaceTime :=
  ((projIcc 0 T hT z.1 : ℝ),z.2)

theorem clampTime_eq_of_mem {T : ℝ} (hT : 0 ≤ T) {z : SpaceTime}
    (hz : z.1 ∈ Icc 0 T) : clampTime hT z = z := by
  cases z with
  | mk t x => simp only [clampTime,projIcc_of_mem hT hz]

private theorem time_directional_eq_zero_of_constant_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
    {t : ℝ} {x : Space} {S : Set ℝ} (ht : t ∈ S) (hS : UniqueDiffWithinAt ℝ S t)
    (hF : ∀ s ∈ S, f (s,x) = f (t,x)) :
    directional (1,0) f (t,x) = 0 := by
  by_cases hf : DifferentiableAt ℝ f (t,x)
  · have hd := hasDerivAt_timeSlice (z := (t,x)) hf
    have h₀ := (hasDerivWithinAt_const t S (f (t,x))).congr_of_mem hF ht
    exact hS.eq_deriv S hd.hasDerivWithinAt h₀
  · simp only [directional,fderiv_zero_of_not_differentiableAt hf,ContinuousLinearMap.zero_apply]

set_option maxHeartbeats 4500000 in
theorem directional_clampedTime_zero_of_not_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) (f : SpaceTime → E)
    {z : SpaceTime} (hz : z.1 ∉ Ioo 0 T) : directional (1,0) (f ∘ clampTime hT) z = 0 := by
  obtain ⟨t,x⟩ := z
  by_cases ht : t ≤ 0
  · apply time_directional_eq_zero_of_constant_slice (S := Iic 0) ht (uniqueDiffOn_Iic 0 t ht)
    intro s hs
    have hs' : s ≤ 0 := hs
    simp only [Function.comp_def,clampTime,projIcc_of_le_left hT hs',projIcc_of_le_left hT ht]
  · have ht' : T ≤ t := le_of_not_gt fun h => hz ⟨lt_of_not_ge ht,h⟩
    apply time_directional_eq_zero_of_constant_slice (S := Ici T) ht' (uniqueDiffOn_Ici T t ht')
    intro s hs
    have hs' : T ≤ s := hs
    simp only [Function.comp_def,clampTime,projIcc_of_right_le hT hs',projIcc_of_right_le hT ht']

theorem directional_clampedTime_eq_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (f : SpaceTime → E) {z : SpaceTime} (hz : z.1 ∈ Ioo 0 T) :
    directional (1,0) (f ∘ clampTime hT) z = directional (1,0) f z := by
  have he : EqOn (f ∘ clampTime hT) f (Ioo 0 T ×ˢ (univ : Set Space)) := by
    intro w hw
    change f (clampTime hT w) = f w
    rw [clampTime_eq_of_mem hT (Ioo_subset_Icc_self hw.1)]
  exact directional_congr (isOpen_Ioo.prod isOpen_univ) (1,0) he ⟨hz,mem_univ z.2⟩

theorem contDiffOn_clampedTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {f : SpaceTime → E}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (f ∘ clampTime hT) (Icc 0 T ×ˢ (univ : Set Space)) :=
  hf.congr fun z hz => congrArg f (clampTime_eq_of_mem hT hz.1)

/-- A spatial multiplier bound obtained on the physical time interval
also holds for the continued coefficient. -/
theorem boundedSobolevCoefficient_clampedTime {T : ℝ} (hT : 0 ≤ T) (f : SpaceTime → ℂ)
    (m : ℕ)
    (hf : ∀ t ∈ Icc 0 T, Sobolev.boundedSobolevCoefficient m (fun x => f (t,x))) :
    ∀ t, Sobolev.boundedSobolevCoefficient m (fun x => f (clampTime hT (t,x))) :=
  fun t => hf (projIcc 0 T hT t) (projIcc 0 T hT t).property

theorem boundedSobolevCoefficient_timeDerivative_clampedTime {T : ℝ} (hT : 0 ≤ T)
    (f : SpaceTime → ℝ) (m : ℕ)
    (hf : ∀ t ∈ Ioo 0 T, Sobolev.boundedSobolevCoefficient m
      (fun x => Complex.ofReal (directional (1,0) f (t,x)))) :
    ∀ t, Sobolev.boundedSobolevCoefficient m
      (fun x => Complex.ofReal (directional (1,0) (f ∘ clampTime hT) (t,x))) := by
  intro t
  by_cases ht : t ∈ Ioo 0 T
  · rw [show (fun x : Space => Complex.ofReal (directional (1,0) (f ∘ clampTime hT) (t,x))) =
      (fun x : Space => Complex.ofReal (directional (1,0) f (t,x))) from
      funext fun x => congrArg Complex.ofReal (directional_clampedTime_eq_of_mem hT f (z := (t,x)) ht)]
    exact hf t ht
  · rw [show (fun x : Space => Complex.ofReal (directional (1,0) (f ∘ clampTime hT) (t,x))) =
      (fun _ : Space => (0:ℂ)) from funext fun x => by
      rw [directional_clampedTime_zero_of_not_mem hT f (z := (t,x)) ht,Complex.ofReal_zero]]
    exact Sobolev.boundedSobolevCoefficient_of_uniform_derivatives contDiff_const
      (fun _ => ⟨0,fun _ => by simp⟩) m

/-- Forming the coefficient and extending its time variable commute,
because only spatial differentiation of the background is involved. -/
theorem jacobiBesselValueCoefficient_clampTime {T : ℝ} (hT : 0 ≤ T)
    (a R : ℝ) (v : SpaceTime → Space) (i : Fin 3) (j : Bool × Fin 3) :
    jacobiBesselValueCoefficient a R (v ∘ clampTime hT) i j =
      jacobiBesselValueCoefficient a R v i j ∘ clampTime hT := by
  funext z
  rfl

end ChaplyginBlowup.Acoustic
