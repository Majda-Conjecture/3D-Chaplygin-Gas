import ChaplyginBlowup.SeedAmplitudeDivergenceGevrey
import ChaplyginBlowup.SeedGevreyPositivePower

/-! The actual spatial coefficients multiplying the normalized angular
primitive in the first acoustic profile have different Mach powers. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

local notation "Op" => (Space →L[ℝ] Space)
local notation "Covector" => (Space →L[ℝ] ℝ)

set_option maxHeartbeats 14000000 in
theorem seedFirstAcoustic_spatialCoefficients_Gevrey
    {a m : Space → Space} {c : Space → ℝ} {q : Space → Covector} {J : Space → Op}
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hc : ContDiff ℝ ∞ c)
    (hq : ContDiff ℝ ∞ q) (hJ : ContDiff ℝ ∞ J)
    {A B C D E R P μ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hR : 0 < R) (hP : 1 ≤ P) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hNormal : ∀ x, ‖m x‖^2 ∈ Icc P⁻¹ P) (hSound : ∀ x, c x ∈ Icc P⁻¹ P)
    (haG : SpatialGevreyL2 a (A*μ) R) (hmG : SpatialGevreySup m B R)
    (hcG : SpatialGevreySup c C R) (hqG : SpatialGevreySup q (D*μ^2) R)
    (hJG : SpatialGevreySup J (E*μ) R) :
    let M := innerSL ℝ (E := Space)
    let r := max (4*R) (max ((3*(2*R))*((‖M‖*B*B)*(3*P)+2)) ((3*R)*(C*(3*P)+2)))
    let K := (∑ i : Fin 3, ‖(EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖)*(4*R*A)+
      ‖(ContinuousLinearMap.id ℝ Covector)‖*D*A
    let U := (lsmul ℝ ℝ (E := Space)).flip
    let I := ContinuousLinearMap.id ℝ Op
    let V := lsmul ℝ ℝ (E := ℝ)
    let b (x : Space) := (‖m x‖^2)⁻¹ • m x
    SpatialGevreyL2 (fun x => (q x (a x)-ChaplyginBlowup.divergence a x) • b x)
      ((‖U‖*(‖U‖*B*P^3)*K)*μ) (4*r) ∧
    SpatialGevreyL2 (fun x => 2*(c x)⁻¹*⟪b x,J x (a x)⟫_ℝ)
      ((‖V‖*(‖V‖*2*P^3)*(‖M‖*(‖U‖*B*P^3)*(‖I‖*E*A)))*μ^2) (8*r) := by
  intro M r K U I V b
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hr₄ : 4*R ≤ r := le_max_left _ _
  have hr : 0 < r := (by positivity : 0 < 4*R).trans_le hr₄
  have hRr : R ≤ r := (by linarith only [hR.le] : R ≤ 4*R).trans hr₄
  let g (x : Space) := ⟪m x,m x⟫_ℝ
  have hg : ContDiff ℝ ∞ g := hm.inner ℝ hm
  have hgr (x : Space) : g x ∈ Icc P⁻¹ P := by
    rw [show g x = ‖m x‖^2 from real_inner_self_eq_norm_sq _]
    exact hNormal x
  have hgG : SpatialGevreySup g (‖M‖*B*B) (2*R) :=
    SpatialGevreySup.bilinear M hm hm hB hB hR.le hmG hmG
  have hgInv := spatialGevreySup_positivePower hg hP (by positivity) (by positivity) (p := -1)
    (by norm_num) hgr hgG
  simp only [Real.rpow_neg_one] at hgInv
  have hgi : ContDiff ℝ ∞ (fun x => (g x)⁻¹) := hg.inv
    (fun x => ((inv_pos.mpr hPpos).trans_le (hgr x).1).ne')
  have hgiG : SpatialGevreySup (fun x => (g x)⁻¹) (P^3) r :=
    spatialGevreySup_mono (by positivity) (by positivity) le_rfl
      ((le_max_left _ _).trans (le_max_right _ _)) hgInv
  have hbS : ContDiff ℝ ∞ b := by
    simp only [b,← real_inner_self_eq_norm_sq]
    exact hgi.smul hm
  have hbG : SpatialGevreySup b (‖U‖*B*P^3) (2*r) := by
    have h := SpatialGevreySup.bilinear U hm hgi hB (pow_nonneg hP₀ _) hr.le
      (spatialGevreySup_mono hB hR.le le_rfl hRr hmG) hgiG
    simp only [b,← real_inner_self_eq_norm_sq]
    exact h
  let d (x : Space) := q x (a x)-ChaplyginBlowup.divergence a x
  have hd : ContDiff ℝ ∞ d := by
    have hdiv : ContDiff ℝ ∞ (ChaplyginBlowup.divergence a) := by
      rw [show ChaplyginBlowup.divergence a = (fun x => ∑ i : Fin 3,
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (directional (axis i) a x)) from
        funext (VectorPotential.divergence_eq_coordinate_sum a)]
      exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
        (contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ ha.contDiffOn))
    exact (hq.clm_apply ha).sub hdiv
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hdG : SpatialGevreyL2 d (K*μ) (2*r) :=
    spatialGevreyL2_mono (by positivity) (by positivity) le_rfl
      (hr₄.trans (by linarith only [hr.le]))
      (seedFirstAcoustic_amplitudeDivergence_grades ha hq hA hD hR.le hμ hμ₁ haG hqG).2.2
  have hVelocity := SpatialGevreyL2.bilinear U hbS hd (by positivity) (by positivity)
    (by positivity) hbG hdG
  have hRad₄ : 2*(2*r) = 4*r := by ring
  have hRad₈ : 2*(4*r) = 8*r := by ring
  constructor
  · change SpatialGevreyL2 (fun x => U (b x) (d x)) _ _
    simpa only [mul_assoc,hRad₄] using hVelocity
  have hCi : ContDiff ℝ ∞ (fun x => (c x)⁻¹) :=
    hc.inv (fun x => ((inv_pos.mpr hPpos).trans_le (hSound x).1).ne')
  have hcInv := spatialGevreySup_positivePower hc hP hC hR.le (p := -1) (by norm_num) hSound hcG
  simp only [Real.rpow_neg_one] at hcInv
  have hciG : SpatialGevreySup (fun x => (c x)⁻¹) (P^3) r :=
    spatialGevreySup_mono (by positivity) (by positivity) le_rfl
      ((le_max_right _ _).trans (le_max_right _ _)) hcInv
  have hConstant : SpatialGevreySup (fun _ : Space => (2:ℝ)) 2 r := by
    intro l x
    cases l with
    | nil => norm_num [orderedDerivative]
    | cons j l =>
      simp only [List.map_cons,Acoustic.orderedDerivative_const_nonempty _ _ (List.cons_ne_nil _ _),
        Pi.zero_apply,norm_zero]
      positivity
  have hConstI := SpatialGevreySup.bilinear V (contDiff_const (c := (2:ℝ))) hCi
    (by norm_num) (pow_nonneg hP₀ _) hr.le hConstant hciG
  have hMultiplier : ContDiff ℝ ∞ (fun x => 2*(c x)⁻¹) := contDiff_const.mul hCi
  let W (x : Space) := J x (a x)
  have hW : ContDiff ℝ ∞ W := hJ.clm_apply ha
  have hWG := SpatialGevreyL2.bilinear I hJ ha (by positivity) (by positivity) hr.le
    (spatialGevreySup_mono (by positivity) hR.le le_rfl hRr hJG)
    (spatialGevreyL2_mono (by positivity) hR.le le_rfl hRr haG)
  let p (x : Space) := ⟪b x,W x⟫_ℝ
  have hp : ContDiff ℝ ∞ p := hbS.inner ℝ hW
  have hpg := SpatialGevreyL2.bilinear M hbS hW (by positivity) (by positivity) (by positivity) hbG hWG
  have hpgEq : (fun x => M (b x) (W x)) = p := by
    funext x
    simp only [p,M,innerSL_apply_apply]
  rw [hpgEq] at hpg
  have hpG : SpatialGevreyL2 p ((‖M‖*(‖U‖*B*P^3)*(‖I‖*E*A))*μ^2) (4*r) := by
    have hCoe : ‖M‖*(‖U‖*B*P^3)*(‖I‖*(E*μ)*(A*μ)) =
        (‖M‖*(‖U‖*B*P^3)*(‖I‖*E*A))*μ^2 := by ring
    exact hCoe ▸ (hRad₄ ▸ hpg)
  have hMulG : SpatialGevreySup (fun x => 2*(c x)⁻¹) (‖V‖*2*P^3) (4*r) :=
    spatialGevreySup_mono (by positivity) (by positivity) le_rfl
      (by linarith only [hr.le]) hConstI
  have hFinal := SpatialGevreyL2.bilinear V hMultiplier hp (by positivity) (by positivity)
    (by positivity) hMulG hpG
  have hFinEq : (fun x => 2*(c x)⁻¹*⟪b x,J x (a x)⟫_ℝ) =
      fun x => V (2*(c x)⁻¹) (p x) := by
    funext x
    simp only [p,W,V,lsmul_apply,smul_eq_mul]
  rw [hFinEq]
  simpa only [mul_assoc,hRad₈] using hFinal

end ChaplyginBlowup.Seed
