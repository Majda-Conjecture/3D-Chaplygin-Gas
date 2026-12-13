import ChaplyginBlowup.LagrangianMassTransport
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Time regularity of the actual inverse-square-root mass coefficient. -/

noncomputable section

open Set
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

section FiniteFlow

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
  {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
  (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 1 v U) (hρ : ContDiffOn ℝ 1 ρ U)
  (hmap : MapsTo (flowLift X) O U)
  (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
  (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)

include hO hU hX hv hρ hmap hflow hMass in
theorem inverseSqrtMass_hasDerivAt_of_contDiffTwo {t : ℝ} {a : Space} (ht : (t, a) ∈ O)
    (hw : 0 < lagrangianMass X ρ (t, a)) :
    HasDerivAt (fun s => (Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹)
      (-(γ (flowLift X (t, a)) / 2) * (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹) t := by
  let w := lagrangianMass X ρ (t, a)
  let r := Real.sqrt w
  let b := γ (flowLift X (t, a)) / 2
  have hr : 0 < r := Real.sqrt_pos.mpr hw
  have hs := (lagrangianMass_hasDerivAt_of_contDiffTwo hO hU hX hv hρ hmap hflow hMass ht).sqrt hw.ne'
  have he : γ (flowLift X (t, a)) * w / (2 * r) = b * r := by
    apply (div_eq_iff (by positivity : (2 : ℝ) * r ≠ 0)).mpr
    calc
      _ = γ (flowLift X (t, a)) * r ^ 2 := by rw [show r ^ 2 = w from Real.sq_sqrt hw.le]
      _ = _ := by dsimp [b]; ring
  have hs' : HasDerivAt (fun s => Real.sqrt (lagrangianMass X ρ (s, a))) (b * r) t := by
    rw [← he]
    exact hs
  have hi := hs'.inv hr.ne'
  change HasDerivAt (fun s => (Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹)
    (-(b * r) / (r ^ 2)) t at hi
  have hf : -(b * r) / (r ^ 2) = -b * r⁻¹ := by
    field_simp
  rwa [hf] at hi

include hO hU hX hv hρ hmap hflow hMass in
theorem inverseSqrtMass_time_lipschitz_of_contDiffTwo {T L C : ℝ} {a : Space}
    (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O) (hL : 0 ≤ L)
    (hw : ∀ s ∈ Icc 0 T, 0 < lagrangianMass X ρ (s, a))
    (hγ : ∀ s ∈ Icc 0 T, |γ (flowLift X (s, a))| ≤ L)
    (hm : ∀ s ∈ Icc 0 T, (Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |(Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹ -
      (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹| ≤ (L / 2 * C) * dist s t := by
  let m (x : ℝ) := (Real.sqrt (lagrangianMass X ρ (x, a)))⁻¹
  let d (x : ℝ) := -(γ (flowLift X (x, a)) / 2) * m x
  have hd (x : ℝ) (hx : x ∈ Icc 0 T) : HasDerivAt m (d x) x :=
    inverseSqrtMass_hasDerivAt_of_contDiffTwo hO hU hX hv hρ hmap hflow hMass (hSlab x hx) (hw x hx)
  have hd_bound (x : ℝ) (hx : x ∈ Icc 0 T) : ‖d x‖ ≤ L / 2 * C := by
    have hp : 0 < m x := inv_pos.mpr (Real.sqrt_pos.mpr (hw x hx))
    have hγ2 : |γ (flowLift X (x, a))| / 2 ≤ L / 2 := by linarith [hγ x hx]
    dsimp only [d]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul hγ2 (hm x hx) hp.le (by positivity)
  have hpair (a₀ b₀ : ℝ) (ha : a₀ ∈ Icc 0 T) (hb : b₀ ∈ Icc 0 T) (hab : a₀ ≤ b₀) :
      |m b₀ - m a₀| ≤ L / 2 * C * (b₀ - a₀) := by
    have hsub := Icc_subset_Icc ha.1 hb.2
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hd x (hsub hx)).hasDerivWithinAt)
      (fun x hx => hd_bound x (hsub (Ico_subset_Icc_self hx))) b₀ (right_mem_Icc.mpr hab)
    simpa only [Real.norm_eq_abs] using h
  change |m s - m t| ≤ L / 2 * C * dist s t
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, abs_sub_comm]
    exact hpair s t hs ht hst
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hpair t s ht hs hts

end FiniteFlow

section Flow

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
  {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
  (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
  (hmap : MapsTo (flowLift X) O U)
  (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
  (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)

include hO hU hX hv hρ hmap hflow hMass in
theorem inverseSqrtMass_hasDerivAt {t : ℝ} {a : Space} (ht : (t, a) ∈ O)
    (hw : 0 < lagrangianMass X ρ (t, a)) :
    HasDerivAt (fun s => (Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹)
      (-(γ (flowLift X (t, a)) / 2) * (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹) t :=
  inverseSqrtMass_hasDerivAt_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) (hρ.of_le (by simp)) hmap hflow hMass ht hw

include hO hU hX hv hρ hmap hflow hMass in
theorem inverseSqrtMass_time_lipschitz {T L C : ℝ} {a : Space}
    (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O) (hL : 0 ≤ L)
    (hw : ∀ s ∈ Icc 0 T, 0 < lagrangianMass X ρ (s, a))
    (hγ : ∀ s ∈ Icc 0 T, |γ (flowLift X (s, a))| ≤ L)
    (hm : ∀ s ∈ Icc 0 T, (Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |(Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹ -
      (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹| ≤ (L / 2 * C) * dist s t :=
  inverseSqrtMass_time_lipschitz_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) (hρ.of_le (by simp)) hmap hflow hMass hSlab hL hw hγ hm hs ht

end Flow

end ChaplyginBlowup.Acoustic
